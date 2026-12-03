/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Bend
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A regular core inside the frozen bend
-/

@[expose] public section

namespace Turaev94.OperatorProofs.BendChart

open RibbonGraphs Set

noncomputable section

private theorem transition_reflect (x : ℝ) :
    Real.smoothTransition (1-x) = 1 - Real.smoothTransition x := by
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1-x))]
  field_simp [(Real.smoothTransition.pos_denom x).ne']
  ring

private theorem normalizer_reflect (t : ℝ) : Bend.normalizer (1-t) = Bend.normalizer t := by
  unfold Bend.normalizer Bend.leftWeight Bend.rightWeight
  rw [show 8*(1-t)-1 = 1-(8*t-6) by ring, show 8*(1-t)-6 = 1-(8*t-1) by ring,
    transition_reflect, transition_reflect]
  ring

private theorem transition_lower {x a : ℝ} (hx : 0 < x) (hx' : x < 1) (ha : 0 < a)
    (h : Real.exp (x⁻¹ - (1-x)⁻¹) ≤ a) : 1 / (1+a) ≤ Real.smoothTransition x := by
  rw [Real.smoothTransition, le_div_iff₀ (Real.smoothTransition.pos_denom _)]
  simp only [expNegInvGlue, ite_eq_right hx.not_ge, ite_eq_right (sub_pos.mpr hx').not_ge]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have eq := Real.exp_add (x⁻¹ - (1-x)⁻¹) (-x⁻¹)
  rw [show x⁻¹ - (1-x)⁻¹ + -x⁻¹ = -(1-x)⁻¹ by ring] at eq
  nlinarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (-x⁻¹)).le, eq]

private theorem transition_samples :
    1/28 ≤ Real.smoothTransition (1/4) ∧ 1/7 ≤ Real.smoothTransition (1/3) := by
  have h3 : Real.exp 3 < 27 := by
    rw [show (3:ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith only [pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 3 ≠ 0)]
  constructor
  · rw [show (28:ℝ) = 1+27 by norm_num]
    apply transition_lower (a := 27) (by norm_num) (by norm_num) (by norm_num)
    exact ((Real.exp_le_exp).mpr (by norm_num)).trans h3.le
  · rw [show (7:ℝ) = 1+6 by norm_num]
    apply transition_lower (a := 6) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1/3:ℝ)⁻¹-(1-1/3)⁻¹ = 3/2 by norm_num]
    have h := Real.exp_add (3/2) (3/2)
    rw [show (3/2:ℝ)+3/2=3 by norm_num] at h
    nlinarith

private theorem normalizer_left {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    27/40 ≤ Bend.normalizer t := by
  have hr := Real.smoothTransition.zero_of_nonpos (show 8*t-6 ≤ 0 by linarith)
  unfold Bend.normalizer Bend.leftWeight Bend.rightWeight
  rw [hr, zero_mul, add_zero]
  have bound {a b : ℝ} (h : a ≤ Real.smoothTransition (8*t-1)) (htb : t ≤ b)
      (ha : a ≤ 1) : (1-Real.smoothTransition (8*t-1)) * (2*t) ≤ (1-a)*(2*b) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases h₀ : t ≤ 4/25
  · linarith [bound (Real.smoothTransition.nonneg _) h₀ (by norm_num)]
  by_cases h₁ : t ≤ 1/6
  · linarith [bound (transition_samples.1.trans
      (Real.smoothTransition.monotone (by linarith : 1/4 ≤ 8*t-1))) h₁ (by norm_num)]
  by_cases h₂ : t ≤ 3/16
  · linarith [bound (transition_samples.2.trans
      (Real.smoothTransition.monotone (by linarith : 1/3 ≤ 8*t-1))) h₂ (by norm_num)]
  by_cases h₃ : t ≤ 1/4
  · have half := transition_reflect (1/2)
    norm_num at half
    have hm : 1/2 ≤ Real.smoothTransition (1/2) := by linarith
    linarith [bound (hm.trans (Real.smoothTransition.monotone (by linarith : 1/2 ≤ 8*t-1)))
      h₃ (by norm_num)]
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

theorem normalizer_bound {t : ℝ} (ht : t ∈ Icc 0 1) : 27/40 ≤ Bend.normalizer t := by
  by_cases h : t ≤ 1/2
  · exact normalizer_left ht.1 h
  · rw [← normalizer_reflect]
    exact normalizer_left (sub_nonneg.mpr ht.2) (by linarith)

/-- Blend two increasing polynomials fixing both ends of the width interval. The chosen
weight puts the core at radius 119/200 after dividing by the bend normalizer. -/
def weight (t : ℝ) := (256 * (5 * ((119/200) * Bend.normalizer t - 2/5)) - 1) / 254

theorem weight_mem {t : ℝ} (ht : t ∈ Icc 0 1) : weight t ∈ Ioo 0 1 := by
  unfold weight
  constructor <;> linarith [normalizer_bound ht, Bend.normalizer_upper ht]

def width (t x : ℝ) := (1-weight t)*x^8 + weight t*(1-(1-x)^8)

theorem radial_midpoint (t : ℝ) :
    Bend.radial (width t (1/2)) = (119/200) * Bend.normalizer t := by
  unfold Bend.radial width weight
  ring

theorem width_zero (t : ℝ) : width t 0 = 0 := by simp [width]
theorem width_one (t : ℝ) : width t 1 = 1 := by simp [width]

def widthSlope (t x : ℝ) := (1-weight t)*8*x^7 + weight t*8*(1-x)^7

theorem hasDerivAt_width (t x : ℝ) : HasDerivAt (width t) (widthSlope t x) x := by
  have h := (((hasDerivAt_id x).pow 8).const_mul (1-weight t)).add
    (((((hasDerivAt_id x).const_sub 1).pow 8).const_sub 1).const_mul (weight t))
  convert h using 1
  · rfl
  · dsimp [widthSlope]
    ring

theorem widthSlope_pos {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) : 0 < widthSlope t x := by
  have h := weight_mem ht
  have hpos := h.1
  have hh := sub_pos.mpr h.2
  unfold widthSlope
  rcases hx.1.eq_or_lt with he | hp
  · subst x
    simpa using h.1
  · exact add_pos_of_pos_of_nonneg (by positivity) (by have := sub_nonneg.mpr hx.2; positivity)

theorem width_strictMono {t : ℝ} (ht : t ∈ Icc 0 1) : StrictMonoOn (width t) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun x _ => (hasDerivAt_width t x).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_width t x).deriv ▸ widthSlope_pos ht (interior_subset hx))

theorem width_image {t : ℝ} (ht : t ∈ Icc 0 1) : width t '' Icc 0 1 = Icc 0 1 := by
  rw [ContinuousOn.image_Icc_of_monotoneOn zero_le_one (fun x _ => (hasDerivAt_width t x).continuousAt.continuousWithinAt)
    (width_strictMono ht).monotoneOn, width_zero, width_one]

end

end Turaev94.OperatorProofs.BendChart
