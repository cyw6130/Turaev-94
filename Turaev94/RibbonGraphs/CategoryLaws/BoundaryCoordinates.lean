/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.FlatIsotopy
public import Turaev94.RibbonGraphs.CategoryLaws.CollarStretch

/-!
# Flat normal coordinates at either boundary

Conjugation by reflection interchanges the two boundary planes. The
resulting motions have smooth extensions stationary on the exterior side.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

theorem Base.inwardHeight_involutive (e : Base) : Involutive e.inwardHeight := by
  cases e <;> intro x <;> simp [Base.inwardHeight]

/-- Express a change of inward distance in the original slab coordinates. -/
def Base.mapInward (e : Base) (f : ℝ → ℝ) (p : Space) : Space :=
  mapHeight (fun z ↦ e.inwardHeight (f (e.inwardHeight z))) p

/-- Reflection interchanging the two slab boundaries. -/
def flipPlane := mapHeight Base.top.inwardHeight

theorem flipPlane_involutive : Involutive flipPlane :=
  fun _ ↦ Prod.ext rfl (Prod.ext rfl (Base.top.inwardHeight_involutive _))

theorem flipPlane_maps_slab : MapsTo flipPlane slab slab := fun _ hp ↦ (Base.top.inwardHeight_mem _).mpr hp

/-- Conjugate both directions of an isotopy by the height reflection. -/
def flipMotion (I : AmbientIsotopy) : AmbientIsotopy := by
  have sm : ContDiff ℝ ∞ flipPlane := by unfold flipPlane mapHeight Base.inwardHeight; fun_prop
  refine {
    forward := fun q ↦ flipPlane (I.forward (q.1,flipPlane q.2)), backward := fun q ↦ flipPlane (I.backward (q.1,flipPlane q.2))
    smooth := sm.comp (I.smooth.comp (contDiff_fst.prodMk (sm.comp contDiff_snd)))
    smooth_inv := sm.comp (I.smooth_inv.comp (contDiff_fst.prodMk (sm.comp contDiff_snd)))
    maps_slab := fun t ht ↦ flipPlane_maps_slab.comp ((I.maps_slab t ht).comp flipPlane_maps_slab)
    inv_maps_slab := fun t ht ↦ flipPlane_maps_slab.comp ((I.inv_maps_slab t ht).comp flipPlane_maps_slab)
    left_inv := fun t ht p hp ↦ ?_, right_inv := fun t ht p hp ↦ ?_
    start := fun p hp ↦ ?_, fixed := fun t ht p hp ↦ ?_ }
  · rw [flipPlane_involutive,I.left_inv t ht _ (flipPlane_maps_slab hp),flipPlane_involutive]
  · rw [flipPlane_involutive,I.right_inv t ht _ (flipPlane_maps_slab hp),flipPlane_involutive]
  · rw [I.start _ (flipPlane_maps_slab hp),flipPlane_involutive]
  · have he : (flipPlane p).2.2 = 0 ∨ (flipPlane p).2.2 = 1 := by
      change 1-p.2.2 = 0 ∨ 1-p.2.2 = 1
      obtain h|h := hp <;> simp [h]
    rw [I.fixed t ht _ he,flipPlane_involutive]

/-- Conjugate a slab isotopy by the flat height coordinate at the indicated boundary. -/
noncomputable def AmbientIsotopy.flatAt (I : AmbientIsotopy) (e : Base) {d : ℝ} (hd : 0 < d) (d1 : d < 1) :
    AmbientIsotopy := match e with
  | .bottom => I.flatBottom hd d1
  | .top => flipMotion ((flipMotion I).flatBottom hd d1)

theorem AmbientIsotopy.flatAt_endpoint (I : AmbientIsotopy) (e : Base) {d : ℝ} (hd : 0 < d) (d1 : d < 1)
    (p : Space) (hp : p ∈ slab) : (I.flatAt e hd d1).endpoint p =
      e.mapInward (collarUp hd) (I.endpoint (e.mapInward (collarDown d) p)) := by
  cases e with
  | bottom => exact I.flatBottom_endpoint hd d1 p hp
  | top =>
    change flipPlane (((flipMotion I).flatBottom hd d1).endpoint (flipPlane p)) = _
    rw [(flipMotion I).flatBottom_endpoint hd d1 _ (flipPlane_maps_slab hp)]
    rfl

theorem AmbientIsotopy.flatAt_exterior (I : AmbientIsotopy) (e : Base) {d : ℝ} (hd : 0 < d) (d1 : d < 1)
    (t : ℝ) (p : Space) (hp : e.inwardHeight p.2.2 ≤ 0) :
    (I.flatAt e hd d1).forward (t,p) = p ∧ (I.flatAt e hd d1).backward (t,p) = p := by
  cases e with
  | bottom => exact ⟨I.flatBottom_fixed_below hd d1 t p hp,I.symm_flatBottom_fixed_below hd d1 t p hp⟩
  | top =>
    constructor
    · exact (congrArg flipPlane ((flipMotion I).flatBottom_fixed_below hd d1 t (flipPlane p) hp)).trans (flipPlane_involutive p)
    · exact (congrArg flipPlane ((flipMotion I).symm_flatBottom_fixed_below hd d1 t (flipPlane p) hp)).trans (flipPlane_involutive p)

end Turaev94.RibbonGraphs

