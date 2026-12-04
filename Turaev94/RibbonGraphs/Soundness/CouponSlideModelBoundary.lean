/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModel

/-!
# Boundary collars for a strand passing a coupon

Use the first free input and last free output for the passing strand. The
bottom comb occupies slots starting at the second input and the top comb
occupies slots starting at the first output. Two translations near the
exterior boundaries join the local slide to these standard intervals.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set ElementaryCoupon LateralPlacement
open scoped ContDiff

/-- Horizontal correction near the two outer faces of the local slide. -/
def collarOffset (k l : ℕ) (z : ℝ) : ℝ :=
  2 * (1 - crossingTime (12*z)) + (l - span (k+1) l) * crossingTime (12*z-11)

/-- Displacement of the passing strand relative to the first boundary slot. -/
def passOffset (k l : ℕ) (early : Bool) (z : ℝ) : ℝ :=
  horizontal (k+1) l early z + collarOffset k l z

theorem contDiff_passOffset (k l : ℕ) (early : Bool) : ContDiff ℝ ∞ (passOffset k l early) := by
  apply (contDiff_horizontal ..).add
  unfold collarOffset
  have := contDiff_crossingTime
  fun_prop

theorem collarOffset_middle (k l : ℕ) {z : ℝ} (hz : z ∈ Icc (1/12 : ℝ) (11/12)) : collarOffset k l z = 0 := by
  simp [collarOffset, crossingTime_top (by linarith [hz.1] : 3/4 ≤ 12*z),
    crossingTime_bottom (by linarith [hz.2] : 12*z-11 ≤ 1/4)]

private theorem horizontal_bottom (k l : ℕ) (early : Bool) {z : ℝ} (hz : z ≤ 1/12) :
    horizontal (k+1) l early z = -2 := by
  cases early <;> simp [horizontal, traverse, crossingTime_bottom (by linarith : 3*z ≤ 1/4),
    crossingTime_bottom (by linarith : 3*z-2 ≤ 1/4)]

private theorem horizontal_top (k l : ℕ) (early : Bool) {z : ℝ} (hz : 11/12 ≤ z) :
    horizontal (k+1) l early z = span (k+1) l := by
  cases early <;> simp [horizontal, traverse, crossingTime_top (by linarith : 3/4 ≤ 3*z),
    crossingTime_top (by linarith : 3/4 ≤ 3*z-2)]

theorem passOffset_bottom (k l : ℕ) (early : Bool) {z : ℝ} (hz : z ≤ 1/48) :
    passOffset k l early z = 0 := by
  simp [passOffset, horizontal_bottom k l early (by linarith : z ≤ 1/12), collarOffset,
    crossingTime_bottom (by linarith : 12*z ≤ 1/4), crossingTime_bottom (by linarith : 12*z-11 ≤ 1/4)]

theorem passOffset_top (k l : ℕ) (early : Bool) {z : ℝ} (hz : 1-1/48 ≤ z) :
    passOffset k l early z = l := by
  simp [passOffset, horizontal_top k l early (by linarith : 11/12 ≤ z), collarOffset,
    crossingTime_top (by linarith : 3/4 ≤ 12*z), crossingTime_top (by linarith : 3/4 ≤ 12*z-11)]

theorem passOffset_le_zero (k l : ℕ) (early : Bool) {z : ℝ} (hz : z ≤ 1/12) :
    passOffset k l early z ≤ 0 := by
  simp only [passOffset, horizontal_bottom k l early hz, collarOffset,
    crossingTime_bottom (by linarith : 12*z-11 ≤ 1/4), mul_zero, add_zero]
  linarith [show 0 ≤ crossingTime (12*z) from Real.smoothTransition.nonneg _]

theorem le_passOffset (k l : ℕ) (early : Bool) {z : ℝ} (hz : 11/12 ≤ z) :
    (l : ℝ) ≤ passOffset k l early z := by
  simp only [passOffset, horizontal_top k l early hz, collarOffset,
    crossingTime_top (by linarith : 3/4 ≤ 12*z), sub_self, mul_zero, zero_add]
  have hspan : (l : ℝ) ≤ span (k+1) l := by unfold span; linarith [Nat.cast_nonneg (α := ℝ) (k+1)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hspan)
    (sub_nonneg.mpr (show crossingTime (12*z-11) ≤ 1 from Real.smoothTransition.le_one _))]

/-- The entire passing band on the prescribed exterior intervals. -/
def passBand (k l : ℕ) (early : Bool) (sign : CrossingSign) (dir : Base) : Band :=
  shiftedBand (0 : Fin 1) dir _ _ (contDiff_passOffset k l early) (contDiff_depth sign)

theorem endpoint_passBand (k l : ℕ) (sign : CrossingSign) (dir : Base) (p : ℝ × ℝ) :
    (isotopy (k+1) l sign).endpoint ((passBand k l true sign dir).param p) =
      (passBand k l false sign dir).param p := by
  obtain ⟨u,z⟩ := p
  change (isotopy (k+1) l sign).forward (1,shiftedParam _ _ _ (u,z)) = shiftedParam _ _ _ (u,z)
  rw [forward_apply,shiftedParam_apply,shiftedParam_apply]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [velocity_at_band, passOffset, passOffset]
  ring

/-- The ambient shear carries the oriented passing band, including its framing. -/
theorem image_oriented_passBand (k l : ℕ) (sign : CrossingSign) (dir : Base) :
    (isotopy (k+1) l sign).tangentEndpoint '' (passBand k l true sign dir).orientedSupport =
      (passBand k l false sign dir).orientedSupport :=
  (isotopy (k+1) l sign).image_orientedSupport
    (fun _ hp ↦ ((mem_shiftedBand_iff ..).mp hp).2) (fun p _ ↦ endpoint_passBand k l sign dir p)

/-- The core of the collared passing strand meets a bottom comb tooth precisely
at the corresponding early crossing. The bottom teeth occupy the slots after the first. -/
theorem passOffset_eq_input_iff (k l : ℕ) (early : Bool) (i : Fin k) {z : ℝ} (hz : z ≤ 1/3) :
    passOffset k l early z = i.succ.val ↔ early = true ∧ z = crossingHeight (k+1) l true i.succ := by
  have hi : (0 : ℝ) < i.succ.val := by exact_mod_cast Nat.zero_lt_succ _
  have lo : (crossingHeight (k+1) l true i.succ) ∈ Ioo (1/12 : ℝ) (1/4) :=
    (crossingHeight_geometry (k+1) l true i.succ .pos).1
  cases early with
  | true =>
    by_cases bottom : z ≤ 1/12
    · have off := passOffset_le_zero k l true bottom
      constructor
      · intro h; linarith
      · rintro ⟨_, rfl⟩; linarith [lo.1]
    · rw [passOffset, collarOffset_middle k l ⟨by linarith, by linarith⟩, add_zero, horizontal_eq_iff]
      simp
  | false =>
    suffices passOffset k l false z ≤ 0 by simp; linarith
    by_cases bottom : z ≤ 1/12
    · exact passOffset_le_zero k l false bottom
    · rw [passOffset, collarOffset_middle k l ⟨by linarith, by linarith⟩, add_zero]
      simp [horizontal, traverse, crossingTime_bottom (by linarith : 3*z-2 ≤ 1/4)]

/-- At an output tooth the crossing occurs only on the late traverse. -/
theorem passOffset_eq_output_iff (k l : ℕ) (early : Bool) (i : Fin l) {z : ℝ} (hz : 2/3 ≤ z) :
    passOffset k l early z = i.val ↔ early = false ∧ z = crossingHeight (k+1) l false i := by
  have hi : (i.val : ℝ) < l := by exact_mod_cast i.isLt
  have lo : (crossingHeight (k+1) l false i) ∈ Ioo (3/4 : ℝ) (11/12) :=
    (crossingHeight_geometry (k+1) l false i .pos).1
  cases early with
  | false =>
    by_cases top : 11/12 ≤ z
    · have off := le_passOffset k l false top
      constructor
      · intro h; linarith
      · rintro ⟨_, rfl⟩; linarith [lo.2]
    · rw [passOffset, collarOffset_middle k l ⟨by linarith, by linarith⟩, add_zero, horizontal_eq_iff]
      simp
  | true =>
    suffices (l : ℝ) ≤ passOffset k l true z by simp; linarith
    by_cases top : 11/12 ≤ z
    · exact le_passOffset k l true top
    · rw [passOffset, collarOffset_middle k l ⟨by linarith, by linarith⟩, add_zero]
      simp [horizontal, traverse, crossingTime_top (by linarith : 3/4 ≤ 3*z), span]
      linarith [Nat.cast_nonneg (α := ℝ) k]

end Turaev94.RibbonGraphs.CouponSlide
