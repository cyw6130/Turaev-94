/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.FlattenedMotion

/-!
# Ambient isotopy in the flat bottom collar

Forward and backward motions in the new height coordinate are mutual
inverses on the closed slab. Their extensions fix the entire lower
half-space pointwise for all times.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

/-- Apply a height coordinate pointwise, preserving both horizontal coordinates. -/
def mapHeight (f : ℝ → ℝ) (p : Space) : Space := (p.1,p.2.1,f p.2.2)

namespace AmbientIsotopy

/-- An ambient motion expressed in a height coordinate that is flat along the bottom plane. -/
noncomputable def flatBottom (I : AmbientIsotopy) {d : ℝ} (hd : 0 < d) (d1 : d < 1) : AmbientIsotopy := by
  let M (J : AmbientIsotopy) (q : ℝ × Space) := J.liftPlane hd ((q.1,q.2.1,q.2.2.1),q.2.2.2)
  have sm (J) : ContDiff ℝ ∞ (M J) := (J.smooth_liftPlane hd d1).comp (by fun_prop)
  have eq (J : AmbientIsotopy) (t : ℝ) (p : Space) (hp : p ∈ slab) :
      M J (t,p) = mapHeight (collarUp hd) (J.forward (Real.smoothTransition t,mapHeight (collarDown d) p)) :=
    J.liftPlane_on_slab hd _ hp
  have tm (t : ℝ) : (Real.smoothTransition t : ℝ) ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have ds {p : Space} (hp : p ∈ slab) : mapHeight (collarDown d) p ∈ slab := collarDown_mem hd d1.le hp
  have us {p : Space} (hp : p ∈ slab) : mapHeight (collarUp hd) p ∈ slab := collarUp_mem hd d1.le hp
  have ud {p : Space} (hp : p ∈ slab) : mapHeight (collarUp hd) (mapHeight (collarDown d) p) = p :=
    Prod.ext rfl (Prod.ext rfl (collarUp_down hd hp.1))
  have du {p : Space} (hp : p ∈ slab) : mapHeight (collarDown d) (mapHeight (collarUp hd) p) = p :=
    Prod.ext rfl (Prod.ext rfl (collarDown_up hd hp.1))
  have ms (J : AmbientIsotopy) (t : ℝ) : MapsTo (fun p ↦ M J (t,p)) slab slab := by
    intro p hp
    change M J (t,p) ∈ slab
    rw [eq J t p hp]
    exact us (J.maps_slab _ (tm t) (ds hp))
  have inv (J : AmbientIsotopy) (t : ℝ) (p : Space) (hp : p ∈ slab) : M J.symm (t,M J (t,p)) = p := by
    rw [eq J.symm t (M J (t,p)) (ms J t hp),eq J t p hp,du (J.maps_slab _ (tm t) (ds hp))]
    change mapHeight (collarUp hd) (J.backward (_,J.forward (_,mapHeight (collarDown d) p))) = p
    rw [J.left_inv _ (tm t) _ (ds hp),ud hp]
  refine {
    forward := M I, backward := M I.symm, smooth := sm I, smooth_inv := sm I.symm
    maps_slab := fun t _ ↦ ms I t, inv_maps_slab := fun t _ ↦ ms I.symm t
    left_inv := fun t _ p hp ↦ inv I t p hp, right_inv := fun t _ p hp ↦ inv I.symm t p hp
    start := fun p hp ↦ ?_, fixed := fun t _ p h ↦ ?_ }
  · rw [eq I 0 p hp,Real.smoothTransition.zero,I.start _ (ds hp),ud hp]
  · have hs : p ∈ slab := by rcases h with h|h <;> change p.2.2 ∈ Icc 0 1 <;> rw [h] <;> norm_num
    have fix : (mapHeight (collarDown d) p).2.2 = 0 ∨ (mapHeight (collarDown d) p).2.2 = 1 := by
      rcases h with h|h
      · exact Or.inl ((congrArg (collarDown d) h).trans (collarDown_zero hd))
      · exact Or.inr ((congrArg (collarDown d) h).trans (collarDown_outer hd d1.le))
    rw [eq I t p hs,I.fixed _ (tm t) _ fix,ud hs]

theorem flatBottom_endpoint (I : AmbientIsotopy) {d : ℝ} (hd : 0 < d) (d1 : d < 1)
    (p : Space) (hp : p ∈ slab) :
    (I.flatBottom hd d1).endpoint p =
      mapHeight (collarUp hd) (I.endpoint (mapHeight (collarDown d) p)) := by
  change I.liftPlane hd ((1,p.1,p.2.1),p.2.2) = _
  rw [I.liftPlane_on_slab hd _ hp]
  simp only [planeMotion,Real.smoothTransition.one]
  rfl

theorem flatBottom_fixed_below (I : AmbientIsotopy) {d : ℝ} (hd : 0 < d) (d1 : d < 1)
    (t : ℝ) (p : Space) (hp : p.2.2 ≤ 0) : (I.flatBottom hd d1).forward (t,p) = p :=
  I.liftPlane_nonpos hd _ hp

theorem symm_flatBottom_fixed_below (I : AmbientIsotopy) {d : ℝ} (hd : 0 < d) (d1 : d < 1)
    (t : ℝ) (p : Space) (hp : p.2.2 ≤ 0) : (I.flatBottom hd d1).backward (t,p) = p :=
  I.symm.liftPlane_nonpos hd _ hp

end AmbientIsotopy

end Turaev94.RibbonGraphs

