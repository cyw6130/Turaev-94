/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.Reparametrization
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Crossing signs under changes of component parameters

Matching spatial images preserves each overpass and underpass. Their tangent
determinant changes sign exactly when one of the two component directions is
reversed. In particular the self-writhe of each component is unchanged.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory Set Function

private noncomputable abbrev PeriodInterval := Ico (0 : ℝ) (2 * Real.pi)

namespace FramedLinkDiagram

variable {m n : ℕ} (L : FramedLinkDiagram m) (M : FramedLinkDiagram n)

private theorem exists_parameter_equiv (i : Fin m) (j : Fin n) (rev : Bool)
    (r : AngularReparametrization) (hr : range (L.curve i) = range (M.curve j))
    (hc : ∀ t, M.curve j (if rev then -(r.angle t) else r.angle t) = L.curve i t) :
    ∃ (e : PeriodInterval ≃ PeriodInterval) (s : PeriodInterval → ℝ), ∀ t,
      M.curve j (e t) = L.curve i t ∧ 0 < s t ∧
      deriv (L.plane i) t = (if rev then -(s t) else s t) • deriv (M.plane j) (e t) := by
  let g (t : ℝ) := if rev then -(r.angle t) else r.angle t
  have dp : Periodic (deriv (M.plane j)) (2 * Real.pi) := fun t ↦ by
    rw [← deriv_comp_add_const, funext (M.periodic_plane j)]
  have period : Periodic (fun t ↦ (M.curve j t, deriv (M.plane j) t)) (2 * Real.pi) := fun t ↦
    Prod.ext (M.periodic_curve j t) (dp t)
  choose v hv hval using fun t : PeriodInterval ↦ period.exists_mem_Ico₀ Real.two_pi_pos (g t)
  let V (t : PeriodInterval) : PeriodInterval := ⟨v t,hv t⟩
  have eq (t : PeriodInterval) : M.curve j (V t) = L.curve i t :=
    (congrArg Prod.fst (hval t)).symm.trans (hc t)
  have inj (D : FramedLinkDiagram n) (a : Fin n) {t u : PeriodInterval}
      (h : D.curve a t = D.curve a u) : t = u :=
    congrArg Prod.snd (D.embedded (show D.lifted (a,t) = D.lifted (a,u) from h))
  have bij : Bijective V := by
    refine ⟨fun t u h ↦ ?_, fun u ↦ ?_⟩
    · have he := (eq t).symm.trans ((congrArg (fun v : PeriodInterval ↦ M.curve j v) h).trans (eq u))
      exact congrArg Prod.snd (L.embedded (show L.lifted (i,t) = L.lifted (i,u) from he))
    · have mem : M.curve j u ∈ range (L.curve i) := hr ▸ mem_range_self _
      obtain ⟨x,hx⟩ := mem
      obtain ⟨z,hz,he⟩ := (L.periodic_curve i).exists_mem_Ico₀ Real.two_pi_pos x
      exact ⟨⟨z,hz⟩, inj M j ((eq ⟨z,hz⟩).trans (he.symm.trans hx))⟩
  refine ⟨Equiv.ofBijective V bij,fun t ↦ deriv r.angle t,fun t ↦ ⟨eq t,r.regular t,?_⟩⟩
  have proj : M.plane j ∘ g = L.plane i := funext fun x ↦
    Complex.ext (congrArg Prod.fst (hc x)) (congrArg (fun p : Turaev94.RibbonGraphs.Space ↦ p.2.2) (hc x))
  have dr := (r.smooth.differentiable (by decide) t.val).hasDerivAt
  have dg : HasDerivAt g (if rev then -(deriv r.angle t.val) else deriv r.angle t.val) t.val := by
    cases rev <;> first | exact dr | exact dr.neg
  have h := (((M.smooth_plane j).differentiable (by decide) (g t)).hasDerivAt.scomp _ dg).deriv
  rw [proj] at h
  exact h.trans (congrArg (_ • ·) (congrArg Prod.snd (hval t)))

private theorem crossing_sign (x y : Bool) {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : d ≠ 0) :
    (if 0 < (if x then -a else a) * (if y then -b else b) * d then (1 : ℤ) else -1) =
      (if x = y then 1 else -1) * (if 0 < d then 1 else -1) := by
  rcases hd.lt_or_gt with h | h <;> cases x <;> cases y <;>
    simp [ha, hb, h, h.asymm, mul_neg_iff, not_lt.mpr ha.le, not_lt.mpr hb.le]

/-- Signed overcrossing counts under a relabeling and smooth reparametrizations of
the spatial components. Reversing one of the two directions negates the count. -/
theorem overcrossingSum_reparametrization (labels : Fin m ≃ Fin n) (rev : Fin m → Bool)
    (r : Fin m → AngularReparametrization)
    (hr : ∀ i, range (L.curve i) = range (M.curve (labels i)))
    (hc : ∀ i t, M.curve (labels i) (if rev i then -((r i).angle t) else (r i).angle t) =
      L.curve i t) (i j : Fin m) :
    L.overcrossingSum i j = (if rev i = rev j then 1 else -1) *
      M.overcrossingSum (labels i) (labels j) := by
  classical
  choose e s he using fun a ↦ L.exists_parameter_equiv M a (labels a) (rev a) (r a) (hr a) (hc a)
  let E : LinkParameter m ≃ LinkParameter n :=
    (Equiv.prodCongrRight e).trans (labels.prodCongr (Equiv.refl _))
  have label (a : LinkParameter m) : (E a).1 = labels a.1 := rfl
  have same (a : LinkParameter m) : M.curve (E a).1 (E a).2 = L.curve a.1 a.2 := (he _ _).1
  have plane (a : LinkParameter m) : M.projected (E a) = L.projected a :=
    Complex.ext (congrArg Prod.fst (same a)) (congrArg (fun p : Turaev94.RibbonGraphs.Space ↦ p.2.2) (same a))
  have depth (a : LinkParameter m) : M.depth (E a).1 (E a).2 = L.depth a.1 a.2 :=
    neg_inj.mp (congrArg (fun p : Turaev94.RibbonGraphs.Space ↦ p.2.1) (same a))
  have cross (a b : LinkParameter m) : (E a,E b) ∈ M.crossings ↔ (a,b) ∈ L.crossings := by
    change (_ = _ ∧ _ < _) ↔ (_ = _ ∧ _ < _)
    rw [plane, plane, depth, depth]
  have area (a b : LinkParameter m) :
      L.tangentDet a b = ((if rev a.1 then -(s a.1 a.2) else s a.1 a.2) *
        (if rev b.1 then -(s b.1 b.2) else s b.1 b.2)) * M.tangentDet (E a) (E b) := by
    simp only [LinkProjection.tangentDet, (he _ _).2.2, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    have par (p : LinkParameter m) : (E p).2 = e p.1 p.2 := rfl
    simp only [par, label]
    ring
  rw [overcrossingSum, overcrossingSum, Finset.mul_sum]
  apply Finset.sum_bij (fun p _ ↦ (E p.1,E p.2))
  · exact fun p hp ↦ M.finite_crossings.mem_toFinset.mpr ((cross _ _).2 (L.finite_crossings.mem_toFinset.mp hp))
  · exact fun _ _ _ _ h ↦ Prod.ext (E.injective (congrArg Prod.fst h)) (E.injective (congrArg Prod.snd h))
  · rintro ⟨a,b⟩ hp
    obtain ⟨u,rfl⟩ := E.surjective a
    obtain ⟨v,rfl⟩ := E.surjective b
    exact ⟨(u,v),L.finite_crossings.mem_toFinset.mpr ((cross u v).1 (M.finite_crossings.mem_toFinset.mp hp)),rfl⟩
  · rintro ⟨a,b⟩ hp
    simp only [label, labels.injective.eq_iff]
    by_cases hij : a.1 = i ∧ b.1 = j
    · obtain ⟨rfl,rfl⟩ := hij
      simp only [and_self, ite_true, area]
      exact crossing_sign (rev a.1) (rev b.1) (he _ _).2.1 (he _ _).2.1
        (M.transverse (E a,E b) ((cross _ _).2 (L.finite_crossings.mem_toFinset.mp hp)))
    · simp only [hij, ite_false, mul_zero]

end FramedLinkDiagram

/-- A presentation of the same unoriented spatial link preserves every self-writhe.
Mixed overcrossing counts record both independent orientation choices. -/
theorem SameUnorientedPresentation.exists_crossing_signs {C : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] {m : ℕ} {P Q : SurgeryPair C m}
    (h : SameUnorientedPresentation P Q) :
    ∃ (labels : Fin m ≃ Fin m) (rev : Fin m → Bool),
      (∀ i, P.link.framing i = Q.link.framing (labels i) ∧
        P.link.writhe i = Q.link.writhe (labels i)) ∧ ∀ i j,
      P.link.overcrossingSum i j = (if rev i = rev j then 1 else -1) *
        Q.link.overcrossingSum (labels i) (labels j) := by
  obtain ⟨_,labels,hl⟩ := h
  choose rev r hc using fun i ↦
    P.link.exists_reparametrization_of_range_eq i Q.link (labels i) (hl i).1
  have hs := P.link.overcrossingSum_reparametrization Q.link labels rev r (fun i ↦ (hl i).1) hc
  exact ⟨labels,rev,fun i ↦ ⟨(hl i).2, by simpa only [ite_true, one_mul, FramedLinkDiagram.writhe] using hs i i⟩,hs⟩

end Turaev94.KirbyCalculus
