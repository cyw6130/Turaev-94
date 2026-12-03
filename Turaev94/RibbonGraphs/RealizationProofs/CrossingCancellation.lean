/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CrossingMotion
public import Turaev94.RibbonGraphs.Stacking

/-!
# A boundary-fixing ambient isotopy for inverse crossings

Following a crossing by its inverse makes each horizontal interval retrace its planar
motion. In the upper half one common depth translation puts the initially left band at
zero depth, as prescribed by the crossing chart. Scaling the whole excursion continuously
produces the isotopy relative to the two boundary planes.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Crossing

open Set
open scoped ContDiff

noncomputable section

/-- Parameter which goes from zero to one in the lower slab and returns in the upper slab. -/
def excursion (z : ℝ) := crossingTime (2*z) - crossingTime (2*z-1)

def depthOffset (d z : ℝ) := -d * crossingTime (2*z-1) * (1-crossingTime (2*z-1))

@[fun_prop] theorem contDiff_excursion : ContDiff ℝ ∞ excursion := by
  unfold excursion
  exact ((contDiff_crossingTime.comp (contDiff_const.mul contDiff_id)).sub
    (contDiff_crossingTime.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

@[fun_prop] theorem contDiff_depthOffset (d : ℝ) : ContDiff ℝ ∞ (depthOffset d) := by
  unfold depthOffset
  have h := contDiff_crossingTime.comp ((contDiff_const.mul contDiff_id).sub contDiff_const :
    ContDiff ℝ ∞ fun z : ℝ ↦ 2*z-1)
  exact (contDiff_const.mul h).mul (contDiff_const.sub h)

def draw (d t : ℝ) (p : Space) : Space :=
  let q := motion d (t*excursion p.2.2) (p.1,p.2.1)
  (q.1,q.2 + t*depthOffset d p.2.2,p.2.2)

def undraw (d t : ℝ) (p : Space) : Space :=
  let q := motionInv d (t*excursion p.2.2) (p.1,p.2.1-t*depthOffset d p.2.2)
  (q.1,q.2,p.2.2)

theorem draw_fixed {z : ℝ} (hz : z = 0 ∨ z = 1) (d t x y : ℝ) :
    draw d t (x,y,z) = (x,y,z) := by
  have ⟨h,h'⟩ : excursion z = 0 ∧ depthOffset d z = 0 := by
    rcases hz with rfl|rfl
    · simp [excursion,depthOffset,crossingTime_bottom (show (0:ℝ) ≤ 1/4 by norm_num),
        crossingTime_bottom (show (-1:ℝ) ≤ 1/4 by norm_num)]
    · norm_num [excursion,depthOffset,crossingTime_top (show 3/4 ≤ (1:ℝ) by norm_num),
        crossingTime_top (show 3/4 ≤ (2:ℝ) by norm_num)]
  simp [draw,h,h',motion_zero]

/-- Ambient isotopy drawing the inverse pair for either choice of overpass. -/
def inversePairIsotopy (d : ℝ) : AmbientIsotopy where
  forward p := draw d p.1 p.2
  backward p := undraw d p.1 p.2
  smooth := by unfold draw; fun_prop
  smooth_inv := by unfold undraw; fun_prop
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv t _ p _ := by
    dsimp only [draw,undraw]
    simp only [add_sub_cancel_right,Prod.mk.eta,motion_leftInverse d _ _]
  right_inv t _ p _ := by
    dsimp only [draw,undraw]
    simp only [Prod.mk.eta,motion_rightInverse d _ _,sub_add_cancel]
  start p _ := by simp [draw,motion_zero]
  fixed t _ p hp := draw_fixed hp ..

private theorem rectangle_x {i : Fin 2} {s : ℝ} (hs : s ∈ Icc 0 1) :
    ((i:ℝ)+1-1/10+s/5) ∈ Icc ((i:ℝ)+9/10) ((i:ℝ)+11/10) :=
  ⟨by linarith [hs.1],by linarith [hs.2]⟩

/-- For each original width parameter the isotopy draws precisely the lower compressed chart. -/
theorem inversePairIsotopy_lower (d : ℝ) (hd : d ≠ 0) (i : Fin 2) {s z : ℝ}
    (hs : s ∈ Icc 0 1) (hz : z ≤ 1) :
    (inversePairIsotopy d).endpoint (rectangleParam i (s,z/2)) =
      compressHeight 0 (shiftedParam i (crossingHorizontal i) (crossingDepth d i) (s,z)) := by
  change draw d 1 _ = _
  rw [rectangleParam_apply,shiftedParam_apply]
  simp only [draw,excursion,depthOffset,one_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    crossingTime_bottom (show z-1 ≤ 1/4 by linarith),sub_zero,mul_zero,zero_mul,add_zero,
    compressHeight,zero_add]
  fin_cases i
  · rw [motion_left d (by simpa using rectangle_x (i := (0 : Fin 2)) hs)]
    simp [crossingHorizontal,crossingDepth]
  · rw [motion_right hd (by convert rectangle_x (i := (1 : Fin 2)) hs using 1 <;> norm_num)]
    simp [crossingHorizontal,crossingDepth,sub_eq_add_neg]

/-- In the upper compressed chart the two input indices are exchanged. -/
theorem inversePairIsotopy_upper (d : ℝ) (hd : d ≠ 0) (i : Fin 2) {s z : ℝ}
    (hs : s ∈ Icc 0 1) (hz : 0 ≤ z) :
    (inversePairIsotopy d).endpoint (rectangleParam i (s,1/2+z/2)) =
      compressHeight (1/2) (shiftedParam i.rev (crossingHorizontal i.rev) (crossingDepth (-d) i.rev) (s,z)) := by
  change draw d 1 _ = _
  rw [rectangleParam_apply,shiftedParam_apply]
  simp only [draw,excursion,depthOffset,one_mul, show 2*(1/2+z/2) = 1+z by ring,
    show 1+z-1 = z by ring, crossingTime_top (show 3/4 ≤ 1+z by linarith),compressHeight]
  fin_cases i
  · rw [motion_left d (by simpa using rectangle_x (i := (0 : Fin 2)) hs)]
    norm_num [crossingHorizontal,crossingDepth,Fin.rev]
    ring
  · rw [motion_right hd (by convert rectangle_x (i := (1 : Fin 2)) hs using 1 <;> norm_num)]
    norm_num [crossingHorizontal,crossingDepth,Fin.rev]
    constructor <;> ring

end

end Turaev94.RibbonGraphs.Crossing
