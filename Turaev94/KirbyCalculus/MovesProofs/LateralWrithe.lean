/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.BlackboardWrithe
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedLateral

/-!
# Blackboard framing in a lateral inclusion

A pictured shear preserves the signed overcrossings of each parametrized annulus.
The two slicings can use independent event lists.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection Set
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}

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

/-- A lateral inclusion preserves the blackboard writhe of every numbered annulus. -/
theorem annulusWrithe_lateralInclusion {H : ColoredRibbonSurface C [] []} {E : StandardProjection H}
    {f : ℝ → ℝ} {i j k} (incl : LateralInclusion G H f i j k)
    (hf : ContDiff ℝ ∞ f) (d : D.SlicedProjection) (e : E.SlicedProjection) (a : Fin G.surface.annuli) :
    annulusWrithe e (j a) = annulusWrithe d a := by
  classical
  let S := (d.generic.finite.preimage_embedding (crossingEvent a)).toFinset
  have mem (t : AnglePair) : t ∈ S ↔ (crossingEvent a t).Occurs := Set.Finite.mem_toFinset _
  have occurs (t : AnglePair) : (crossingEvent (G := H) (j a) t).Occurs ↔ (crossingEvent a t).Occurs :=
    incl.overcrossing_iff (annulusPoint a t.1) (annulusPoint a t.2)
  rw [annulusWrithe_eq_sum_angles e (j a) S (fun t ↦ (mem t).trans (occurs t).symm),
    annulusWrithe_eq_sum_angles d a S mem]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have h : G.surface.Overcrossing (annulusPoint a t.1) (annulusPoint a t.2) := (mem t).mp ht
  have area := incl.tangent_area hf _ _ (congrArg Prod.snd h.1)
  change pictureArea (H.surface.tangent (annulusPoint (j a) t.1))
    (H.surface.tangent (annulusPoint (j a) t.2)) = _ at area
  rw [area]

/-- A lateral inclusion transports the directed core at all real angles,
including angles outside the fundamental turn. -/
theorem directedCircle_lateralInclusion {H : ColoredRibbonSurface C [] []}
    {f : ℝ → ℝ} {i j k} (incl : LateralInclusion G H f i j k)
    (a : Fin G.surface.annuli) (θ : ℝ) :
    directedCircle (H.surface.annulus (j a)) θ =
      lateralShift f (directedCircle (G.surface.annulus a) θ) := by
  unfold directedCircle
  rw [incl.direction a]
  let t := (if (G.surface.annulus a).increasing then θ else -θ) / (2 * Real.pi)
  obtain ⟨n,hn⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one t 0
  have ht : t - n • (1 : ℝ) ∈ Icc 0 1 := Ico_subset_Icc_self (by simpa using hn.1)
  have old := (G.surface.annulus a).periodic (1/2) (by norm_num)
  have newCore := (H.surface.annulus (j a)).periodic (1/2) (by norm_num)
  exact (newCore.sub_zsmul_eq n).symm.trans ((incl.annulus a (_,1/2) ⟨ht,by norm_num⟩).trans
    (congrArg (lateralShift f) (old.sub_zsmul_eq n)))

end Turaev94.KirbyCalculus
