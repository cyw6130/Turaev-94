/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation

/-!
# Writhe of a sliced annulus in link coordinates

When the core of a blackboard annulus is the displayed link curve, its signed
slice count is precisely the writhe of that component. Converting radians to
turns matches the two half-open angular domains. The viewer convention negates
ambient depth, and the two tangent rescalings have positive product.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection Set

/-- Radians and turns on the respective half-open fundamental intervals. -/
noncomputable def angleInTurns : Ico (0 : ℝ) (2 * Real.pi) ≃ Ico (0 : ℝ) 1 where
  toFun t := ⟨t.val / (2 * Real.pi), div_nonneg t.property.1 (by positivity),
    (div_lt_one (by positivity)).2 t.property.2⟩
  invFun t := ⟨2 * Real.pi * t.val, mul_nonneg (by positivity) t.property.1,
    mul_lt_of_lt_one_right (by positivity) t.property.2⟩
  left_inv t := Subtype.ext (by dsimp; field_simp)
  right_inv t := Subtype.ext (by dsimp; field_simp)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G : ColoredRibbonSurface C [] []} {D : StandardProjection G} {m : ℕ}

/-- The geometric core point of a specified annulus at a radian angle. -/
noncomputable def annulusPoint (a : Fin G.surface.annuli) (t : Ico (0 : ℝ) (2 * Real.pi)) :
    G.surface.CorePoint := ⟨.inr a, angleInTurns t⟩

theorem annulusPoint_injective (a : Fin G.surface.annuli) :
    Function.Injective (annulusPoint a) := by
  intro t u h
  exact angleInTurns.injective (Sigma.mk.inj_iff.mp h).2.eq

theorem exists_annulusPoint (a : Fin G.surface.annuli) (p : G.surface.CorePoint)
    (hp : p.1 = .inr a) : ∃ t, annulusPoint a t = p := by
  obtain ⟨tag,t⟩ := p
  change tag = .inr a at hp
  subst tag
  exact ⟨angleInTurns.symm t, congrArg (fun z : Ico (0 : ℝ) 1 ↦ (⟨.inr a,z⟩ : G.surface.CorePoint)) (angleInTurns.apply_symm_apply _)⟩

private def selfEvent (a : Fin G.surface.annuli) : Event G → Prop
  | .crossing p q => p.1 = .inr a ∧ q.1 = .inr a
  | _ => False

private theorem contribution_eq_zero (a : Fin G.surface.annuli) (e : Event G) (h : ¬ selfEvent a e) :
    annulusWritheContribution G a e = 0 := by
  cases e with
  | crossing p q => exact ite_eq_right h
  | _ => rfl

open scoped Classical in
private theorem annulusWrithe_eq_sum_selfEvents (d : D.SlicedProjection) (a : Fin G.surface.annuli) :
    annulusWrithe d a = ∑ e ∈ d.slices.events.toFinset.filter (selfEvent a),
      annulusWritheContribution G a e := by
  classical
  have span (e : Event G) : e.lower D ≤ e.upper D := by
    cases e with
    | coupon q => exact (D.frame q).height_pos.le
    | _ => exact le_rfl
  have nodup : d.slices.events.Nodup :=
    d.ordered.imp fun {e f} h he ↦ by subst f; exact (span e).not_gt h
  rw [annulusWrithe, ← List.sum_toFinset _ nodup]
  exact (Finset.sum_filter_of_ne fun e _ hn ↦ by
    by_contra h
    exact hn (contribution_eq_zero a e h)).symm

private abbrev AnglePair := Ico (0 : ℝ) (2 * Real.pi) × Ico (0 : ℝ) (2 * Real.pi)

private noncomputable def crossingEvent (a : Fin G.surface.annuli) : AnglePair ↪ Event G where
  toFun t := .crossing (annulusPoint a t.1) (annulusPoint a t.2)
  inj' := fun _ _ he ↦ Prod.ext ((annulusPoint_injective a) (Event.crossing.inj he).1)
    ((annulusPoint_injective a) (Event.crossing.inj he).2)

private theorem annulusWrithe_eq_sum_angles (d : D.SlicedProjection) (a : Fin G.surface.annuli)
    (S : Finset AnglePair) (hS : ∀ t, t ∈ S ↔ (crossingEvent a t).Occurs) :
    annulusWrithe d a = ∑ t ∈ S, if 0 < pictureArea (G.surface.tangent (annulusPoint a t.1))
      (G.surface.tangent (annulusPoint a t.2)) then 1 else -1 := by
  classical
  have eq : d.slices.events.toFinset.filter (selfEvent a) = S.map (crossingEvent a) := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, d.complete, Finset.mem_map]
    constructor
    · rintro ⟨occurs,self⟩
      cases e with
      | crossing p q =>
        obtain ⟨t,rfl⟩ := exists_annulusPoint a p self.1
        obtain ⟨u,rfl⟩ := exists_annulusPoint a q self.2
        exact ⟨(t,u),(hS _).2 occurs,rfl⟩
      | _ => exact self.elim
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(hS t).1 ht,rfl,rfl⟩
  rw [annulusWrithe_eq_sum_selfEvents,eq,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro t _
  exact ite_eq_left ⟨rfl,rfl⟩

/-- Equality of the parametrized cores on one turn extends across the annular seams. -/
theorem _root_.Turaev94.RibbonGraphs.Annulus.core_param_eq_of_eqOn (A B : Annulus)
    (core : EqOn (fun t ↦ A.param (t,1/2)) (fun t ↦ B.param (t,1/2)) (Icc 0 1)) (t : ℝ) :
    A.param (t,1/2) = B.param (t,1/2) := by
  obtain ⟨n,hn⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one t 0
  have ht : t - n • (1 : ℝ) ∈ Icc 0 1 := Ico_subset_Icc_self (by simpa using hn.1)
  have ha := A.periodic (1/2) (by norm_num)
  have hb := B.periodic (1/2) (by norm_num)
  exact (ha.sub_zsmul_eq n).symm.trans ((core ht).trans (hb.sub_zsmul_eq n))

/-- Moving the rest of a sliced graph preserves the framing of a designated annulus
whenever the two charts agree on its parametrized core for one full turn. -/
theorem annulusWrithe_eq_of_core_eqOn {H : ColoredRibbonSurface C [] []} {E : StandardProjection H}
    (d : D.SlicedProjection) (e : E.SlicedProjection) (a : Fin G.surface.annuli)
    (b : Fin H.surface.annuli)
    (core : EqOn (G.surface.coreCurve (.inr a)) (H.surface.coreCurve (.inr b)) (Icc 0 1)) :
    annulusWrithe d a = annulusWrithe e b := by
  classical
  have curve : G.surface.coreCurve (.inr a) = H.surface.coreCurve (.inr b) :=
    funext ((G.surface.annulus a).core_param_eq_of_eqOn (H.surface.annulus b) core)
  have occurs (t : AnglePair) : (crossingEvent a t).Occurs ↔ (crossingEvent b t).Occurs := by
    change (picture (G.surface.coreCurve (.inr a) _) = picture (G.surface.coreCurve (.inr a) _) ∧
      (G.surface.coreCurve (.inr a) _).2.1 < (G.surface.coreCurve (.inr a) _).2.1) ↔ _
    rw [curve]
    rfl
  let S := (d.generic.finite.preimage_embedding (crossingEvent a)).toFinset
  have mem (t : AnglePair) : t ∈ S ↔ (crossingEvent a t).Occurs := Set.Finite.mem_toFinset _
  rw [annulusWrithe_eq_sum_angles d a S mem,
    annulusWrithe_eq_sum_angles e b S (fun t ↦ (mem t).trans (occurs t))]
  apply Finset.sum_congr rfl
  intro t _
  have projected := congrArg (picture ∘ ·) curve
  change (if 0 < pictureArea (deriv (picture ∘ G.surface.coreCurve (.inr a)) _)
    (deriv (picture ∘ G.surface.coreCurve (.inr a)) _) then _ else _) = _
  rw [projected]
  rfl

variable (a : Fin G.surface.annuli) (L : FramedLinkDiagram m) (i : Fin m)
  (core : ∀ t, (G.surface.annulus a).param (t,1/2) = L.curve i (2 * Real.pi * t))

include core

theorem coreCurve_annulusPoint (t : Ico (0 : ℝ) (2 * Real.pi)) :
    G.surface.coreCurve (.inr a) (angleInTurns t) = L.curve i t := by
  change (G.surface.annulus a).param (_, 1/2) = _
  rw [core]
  change L.curve i (2 * Real.pi * (t.val / (2 * Real.pi))) = _
  congr 1
  field_simp

theorem overcrossing_annulusPoint_iff (t u : Ico (0 : ℝ) (2 * Real.pi)) :
    G.surface.Overcrossing (annulusPoint a t) (annulusPoint a u) ↔
      ((i,t),(i,u)) ∈ L.crossings := by
  change (picture (G.surface.coreCurve (.inr a) (angleInTurns t)) =
      picture (G.surface.coreCurve (.inr a) (angleInTurns u)) ∧
    (G.surface.coreCurve (.inr a) (angleInTurns t)).2.1 <
      (G.surface.coreCurve (.inr a) (angleInTurns u)).2.1) ↔ _
  simp only [coreCurve_annulusPoint a L i core, picture, LinkProjection.curve, Prod.mk.injEq, neg_lt_neg_iff]
  change ((_ ∧ _) ∧ _) ↔ L.plane i t = L.plane i u ∧ _
  rw [Complex.ext_iff]

theorem tangent_annulusPoint (t : Ico (0 : ℝ) (2 * Real.pi)) :
    let v := deriv (L.plane i) t
    G.surface.tangent (annulusPoint a t) = (2 * Real.pi * v.re, 2 * Real.pi * v.im) := by
  have hf : G.surface.projectedCore (.inr a) = fun s ↦
      ((L.plane i (2 * Real.pi * s)).re, (L.plane i (2 * Real.pi * s)).im) := by
    funext s
    exact congrArg picture (core s)
  change deriv (G.surface.projectedCore (.inr a)) (angleInTurns t).val = _
  rw [hf]
  let z := (angleInTurns t).val
  have he : 2 * Real.pi * z = t.val := by change 2 * Real.pi * (_ / _) = _; field_simp
  have hp := ((L.smooth_plane i).differentiable (by decide) (2 * Real.pi * z)).hasDerivAt
  have hθ := (hasDerivAt_id z).const_mul (2 * Real.pi)
  have h := hp.scomp z hθ
  have hh := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z h).prodMk
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z h)
  refine hh.deriv.trans ?_
  simp [he]

/-- The measured writhe of a designated annulus equals the signed self-crossing
sum of its displayed core curve. -/
theorem annulusWrithe_eq_writhe_of_core (d : D.SlicedProjection) :
    annulusWrithe d a = L.writhe i := by
  classical
  let ev (p : LinkParameter m × LinkParameter m) : Event G :=
    .crossing (annulusPoint a p.1.2) (annulusPoint a p.2.2)
  let count (p : LinkParameter m × LinkParameter m) : ℤ :=
    if 0 < L.tangentDet p.1 p.2 then 1 else -1
  let selfs := L.finite_crossings.toFinset.filter fun p ↦ p.1.1 = i ∧ p.2.1 = i
  have mem_self (p) : p ∈ selfs ↔ p ∈ L.crossings ∧ p.1.1 = i ∧ p.2.1 = i := by simp [selfs]
  let events := d.slices.events.toFinset.filter (selfEvent a)
  have mem_event (e) : e ∈ events ↔ e.Occurs ∧ selfEvent a e := by simp [events, d.complete]
  have sum_eq : ∑ p ∈ selfs, count p = ∑ e ∈ events, annulusWritheContribution G a e := by
    apply Finset.sum_bij (fun p _ ↦ ev p)
    · rintro ⟨⟨j,t⟩,k,u⟩ hp
      obtain ⟨hc,hj,hk⟩ := (mem_self _).mp hp
      change j = i at hj
      change k = i at hk
      subst j k
      exact (mem_event _).2 ⟨(overcrossing_annulusPoint_iff a L _ core _ _).2 hc,rfl,rfl⟩
    · rintro ⟨⟨j,t⟩,k,u⟩ hp ⟨⟨j',v⟩,k',w⟩ hq he
      obtain ⟨_,hj,hk⟩ := (mem_self _).mp hp
      obtain ⟨_,hj',hk'⟩ := (mem_self _).mp hq
      have ht := (annulusPoint_injective a) (Event.crossing.inj he).1
      have hu := (annulusPoint_injective a) (Event.crossing.inj he).2
      exact Prod.ext (Prod.ext (hj.trans hj'.symm) ht) (Prod.ext (hk.trans hk'.symm) hu)
    · intro e he
      obtain ⟨hc,h⟩ := (mem_event _).mp he
      cases e with
      | crossing p q =>
        obtain ⟨t,rfl⟩ := exists_annulusPoint a p h.1
        obtain ⟨u,rfl⟩ := exists_annulusPoint a q h.2
        exact ⟨((i,t),(i,u)), (mem_self _).2 ⟨(overcrossing_annulusPoint_iff a L i core t u).1 hc,rfl,rfl⟩,rfl⟩
      | _ => exact h.elim
    · rintro ⟨⟨j,t⟩,k,u⟩ hp
      obtain ⟨_,hj,hk⟩ := (mem_self _).mp hp
      change j = i at hj
      change k = i at hk
      subst j k
      have tag (z) : (annulusPoint a z).1 = .inr a := rfl
      simp only [ev, count, annulusWritheContribution, tag, and_self, ite_true]
      rw [tangent_annulusPoint a L _ core t, tangent_annulusPoint a L _ core u]
      congr 1
      apply propext
      let v := deriv (L.plane i) t.val
      let w := deriv (L.plane i) u.val
      let k := 2 * Real.pi
      change 0 < v.re * w.im - v.im * w.re ↔ 0 < (k*v.re)*(k*w.im) - (k*v.im)*(k*w.re)
      rw [show (k*v.re)*(k*w.im) - (k*v.im)*(k*w.re) = k^2 * (v.re*w.im - v.im*w.re) by ring]
      exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (by dsimp [k]; positivity))).symm
  exact (annulusWrithe_eq_sum_selfEvents d a).trans (sum_eq.symm.trans (Finset.sum_filter _ _))

end Turaev94.KirbyCalculus
