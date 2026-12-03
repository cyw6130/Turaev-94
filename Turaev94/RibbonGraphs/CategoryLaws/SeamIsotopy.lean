/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp

/-!
# Gluing smooth exterior extensions of the two half-slab motions

Each compressed motion extends by the identity across the seam. Adding
the two smooth displacements yields the piecewise motion on the closed
halves and gives a jointly smooth inverse by the same construction.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped ContDiff Topology

private def expandHalf (a : ℝ) (p : Space) : Space := (p.1,p.2.1,2*(p.2.2-a))

private theorem expand_compress (a : ℝ) (p : Space) : expandHalf a (compressHeight a p) = p := by
  exact Prod.ext rfl (Prod.ext rfl (by change 2*(a+p.2.2/2-a)=_; ring))

private theorem compress_expand (a : ℝ) (p : Space) : compressHeight a (expandHalf a p) = p := by
  exact Prod.ext rfl (Prod.ext rfl (by change a+2*(p.2.2-a)/2=_; ring))

private noncomputable def halfMotion (a : ℝ) (I : AmbientIsotopy) (q : ℝ × Space) : Space :=
  compressHeight a (I.forward (Real.smoothTransition q.1,expandHalf a q.2))

private noncomputable def joinedMotion (I J : AmbientIsotopy) (q : ℝ × Space) : Space :=
  if q.2.2.2 ≤ 1/2 then halfMotion 0 I q else halfMotion (1/2) J q

private theorem time_mem (t : ℝ) : (Real.smoothTransition t : ℝ) ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem smooth_halfMotion (a : ℝ) (I : AmbientIsotopy) : ContDiff ℝ ∞ (halfMotion a I) := by
  have E : ContDiff ℝ ∞ (expandHalf a) := by unfold expandHalf; fun_prop
  have F : ContDiff ℝ ∞ (compressHeight a) := by unfold compressHeight; fun_prop
  exact F.comp (I.smooth.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (E.comp contDiff_snd)))

private theorem joined_lower (I J : AmbientIsotopy) (t : ℝ) (p : Space) (hp : p ∈ slab) :
    joinedMotion I J (t,compressHeight 0 p) = compressHeight 0 (I.forward (Real.smoothTransition t,p)) := by
  rw [joinedMotion,ite_eq_left (by change 0+p.2.2/2 ≤ 1/2; linarith [hp.2]),halfMotion,expand_compress]

private theorem joined_upper (I J : AmbientIsotopy) (t : ℝ) (p : Space) (hp : p ∈ slab) :
    joinedMotion I J (t,compressHeight (1/2) p) = compressHeight (1/2) (J.forward (Real.smoothTransition t,p)) := by
  by_cases h : 0 < p.2.2
  · rw [joinedMotion,ite_eq_right (by change ¬1/2+p.2.2/2 ≤ 1/2; linarith),halfMotion,expand_compress]
  · have hz : p.2.2 = 0 := le_antisymm (not_lt.mp h) hp.1
    rw [J.fixed _ (time_mem _) p (.inl hz)]
    let q := compressHeight (1/2) p
    have hq : q.2.2 = 1/2 := by change 1/2+p.2.2/2=1/2; rw [hz]; ring
    change joinedMotion I J (t,q) = q
    rw [joinedMotion,ite_eq_left hq.le, halfMotion,I.fixed _ (time_mem _) _ (.inr ?_), compress_expand]
    change 2*(q.2.2-0)=1
    rw [hq]
    norm_num

private theorem split_slab {p : Space} (hp : p ∈ slab) :
    (∃ x ∈ slab, p = compressHeight 0 x) ∨ ∃ x ∈ slab, p = compressHeight (1/2) x := by
  by_cases h : p.2.2 ≤ 1/2
  · exact Or.inl ⟨expandHalf 0 p,⟨by change 0 ≤ 2*(p.2.2-0); linarith [hp.1],
      by change 2*(p.2.2-0) ≤ 1; linarith⟩,(compress_expand ..).symm⟩
  · exact Or.inr ⟨expandHalf (1/2) p,⟨by change 0 ≤ 2*(p.2.2-1/2); linarith,
      by change 2*(p.2.2-1/2) ≤ 1; linarith [hp.2]⟩,(compress_expand ..).symm⟩

private theorem joined_maps_slab (I J : AmbientIsotopy) (t : ℝ) :
    MapsTo (fun x ↦ joinedMotion I J (t,x)) slab slab := by
  intro p hp
  change joinedMotion I J (t,p) ∈ slab
  obtain ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ := split_slab hp
  · rw [joined_lower _ _ _ _ hx]
    have bounds := I.maps_slab _ (time_mem t) hx
    change 0 ≤ 0+_/2 ∧ 0+_/2 ≤ 1
    constructor <;> linarith [bounds.1,bounds.2]
  · rw [joined_upper _ _ _ _ hx]
    have bounds := J.maps_slab _ (time_mem t) hx
    change 0 ≤ 1/2+_/2 ∧ 1/2+_/2 ≤ 1
    constructor <;> linarith [bounds.1,bounds.2]

private theorem joined_inverse (I J : AmbientIsotopy) (t : ℝ) (p : Space) (hp : p ∈ slab) :
    joinedMotion I.symm J.symm (t,joinedMotion I J (t,p)) = p := by
  obtain ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ := split_slab hp
  · rw [joined_lower _ _ _ _ hx,joined_lower _ _ _ _ (I.maps_slab _ (time_mem t) hx)]
    exact congrArg _ (I.left_inv _ (time_mem t) x hx)
  · rw [joined_upper _ _ _ _ hx,joined_upper _ _ _ _ (J.maps_slab _ (time_mem t) hx)]
    exact congrArg _ (J.left_inv _ (time_mem t) x hx)

private theorem exists_isotopy_of_smooth_join {I J : AmbientIsotopy}
    (forward : ContDiff ℝ ∞ (joinedMotion I J)) (backward : ContDiff ℝ ∞ (joinedMotion I.symm J.symm)) :
    ∃ F : AmbientIsotopy, ∀ p ∈ slab,
      F.endpoint (compressHeight 0 p) = compressHeight 0 (I.endpoint p) ∧
      F.endpoint (compressHeight (1/2) p) = compressHeight (1/2) (J.endpoint p) := by
  let F : AmbientIsotopy := {
    forward := joinedMotion I J, backward := joinedMotion I.symm J.symm
    smooth := forward, smooth_inv := backward
    maps_slab := fun t _ ↦ joined_maps_slab I J t
    inv_maps_slab := fun t _ ↦ joined_maps_slab I.symm J.symm t
    left_inv := fun t _ ↦ joined_inverse I J t
    right_inv := fun t _ ↦ joined_inverse I.symm J.symm t
    start := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ := split_slab hp
      · rw [joined_lower _ _ _ _ hx,Real.smoothTransition.zero,I.start _ hx]
      · rw [joined_upper _ _ _ _ hx,Real.smoothTransition.zero,J.start _ hx]
    fixed := by
      intro t _ p hp
      obtain h|h := hp
      · rw [joinedMotion,ite_eq_left (by change p.2.2 ≤ 1/2; rw [h]; norm_num),halfMotion,
          I.fixed _ (time_mem _) _ (.inl ?_),compress_expand]
        change 2*(p.2.2-0)=0
        rw [h]; norm_num
      · rw [joinedMotion,ite_eq_right (by change ¬p.2.2 ≤ 1/2; rw [h]; norm_num),halfMotion,
          J.fixed _ (time_mem _) _ (.inr ?_),compress_expand]
        change 2*(p.2.2-1/2)=1
        rw [h]; norm_num }
  refine ⟨F,fun p hp ↦ ?_⟩
  exact ⟨(joined_lower I J 1 p hp).trans (by rw [Real.smoothTransition.one]; rfl),
    (joined_upper I J 1 p hp).trans (by rw [Real.smoothTransition.one]; rfl)⟩

private theorem smooth_join_exterior {I J : AmbientIsotopy}
    (upper : ∀ t (p : Space), 1 ≤ p.2.2 → I.forward (t,p) = p)
    (lower : ∀ t (p : Space), p.2.2 ≤ 0 → J.forward (t,p) = p) : ContDiff ℝ ∞ (joinedMotion I J) := by
  have eq : joinedMotion I J = fun q ↦ halfMotion 0 I q + halfMotion (1/2) J q - q.2 := by
    funext q
    unfold joinedMotion
    split_ifs with h
    · have fix : halfMotion (1/2) J q = q.2 := by
        rw [halfMotion,lower,compress_expand]
        change 2*(q.2.2.2-1/2) ≤ 0
        linarith
      rw [fix,add_sub_cancel_right]
    · have fix : halfMotion 0 I q = q.2 := by
        rw [halfMotion,upper,compress_expand]
        change 1 ≤ 2*(q.2.2.2-0)
        linarith
      rw [fix,add_comm,add_sub_cancel_right]
  rw [eq]
  exact ((smooth_halfMotion 0 I).add (smooth_halfMotion (1/2) J)).sub contDiff_snd

/-- Glue smooth extensions which equal the identity on the exterior side of the joining plane. -/
theorem exists_isotopy_of_exterior {I J : AmbientIsotopy}
    (upper : ∀ t (p : Space), 1 ≤ p.2.2 → I.forward (t,p) = p ∧ I.backward (t,p) = p)
    (lower : ∀ t (p : Space), p.2.2 ≤ 0 → J.forward (t,p) = p ∧ J.backward (t,p) = p) :
    ∃ F : AmbientIsotopy, ∀ p ∈ slab,
      F.endpoint (compressHeight 0 p) = compressHeight 0 (I.endpoint p) ∧
      F.endpoint (compressHeight (1/2) p) = compressHeight (1/2) (J.endpoint p) :=
  exists_isotopy_of_smooth_join
    (smooth_join_exterior (fun t p h ↦ (upper t p h).1) (fun t p h ↦ (lower t p h).1))
    (smooth_join_exterior (fun t p h ↦ (upper t p h).2) (fun t p h ↦ (lower t p h).2))

end Turaev94.RibbonGraphs
