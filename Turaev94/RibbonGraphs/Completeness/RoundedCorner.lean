/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smooth rounding of a polygonal corner

In a parameter window rescaled to `[0,1]`, the vertex is at `1/2`. Interpolating the
two edge velocities by a monotone smooth transition gives exact affine tails. Strict
positivity of the transition derivative on the open window controls critical points
of the rounded height even when the incoming and outgoing slopes have equal magnitudes.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RoundedCorner

open Set intervalIntegral
open scoped ContDiff Interval

noncomputable section

/-- Integral of the smooth interpolation weight for the outgoing velocity. -/
def primitive (u : ℝ) : ℝ := ∫ x in 0..u, Real.smoothTransition x

theorem hasDerivAt_primitive (u : ℝ) : HasDerivAt primitive (Real.smoothTransition u) u :=
  integral_hasDerivAt_right (Real.smoothTransition.continuous.intervalIntegrable ..)
    Real.smoothTransition.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    Real.smoothTransition.continuous.continuousAt

theorem contDiff_primitive : ContDiff ℝ ∞ primitive := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_primitive u).differentiableAt, ?_⟩
  rw [funext fun u ↦ (hasDerivAt_primitive u).deriv]
  exact Real.smoothTransition.contDiff

theorem primitive_of_nonpos {u : ℝ} (hu : u ≤ 0) : primitive u = 0 := by
  calc
    _ = ∫ _ in (0 : ℝ)..u, (0 : ℝ) := integral_congr fun x hx ↦
      Real.smoothTransition.zero_of_nonpos ((uIcc_of_ge hu ▸ hx).2)
    _ = 0 := by simp

private theorem primitive_one : primitive 1 = 1/2 := by
  have reflect (x : ℝ) : Real.smoothTransition (1-x) = 1 - Real.smoothTransition x := by
    unfold Real.smoothTransition
    rw [sub_sub_cancel, add_comm (expNegInvGlue (1-x))]
    field_simp [(Real.smoothTransition.pos_denom x).ne']
    ring
  have h := integral_comp_sub_left (a := (0:ℝ)) (b := 1) Real.smoothTransition 1
  simp only [sub_self, sub_zero] at h
  simp_rw [reflect] at h
  rw [integral_sub (continuous_const.intervalIntegrable ..)
    (Real.smoothTransition.continuous.intervalIntegrable ..), integral_const] at h
  dsimp only [primitive]
  simp only [sub_zero, smul_eq_mul, mul_one] at h
  linarith


theorem primitive_of_one_le {u : ℝ} (hu : 1 ≤ u) : primitive u = u - 1/2 := by
  have tail : (∫ x in (1:ℝ)..u, Real.smoothTransition x) = u-1 := by
    calc
      _ = ∫ _ in (1 : ℝ)..u, (1 : ℝ) := integral_congr fun x hx ↦
        Real.smoothTransition.one_of_one_le ((uIcc_of_le hu ▸ hx).1)
      _ = _ := by simp
  have h := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (Real.smoothTransition.continuous.intervalIntegrable 0 1)
    (Real.smoothTransition.continuous.intervalIntegrable 1 u)
  change primitive 1 + _ = primitive u at h
  rw [primitive_one, tail] at h
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Rounding at `p` with incoming velocity `a` and outgoing velocity `b` in normalized
parameter coordinates. Multiplying both velocities by the window length rescales the rounding. -/
def curve (p a b : V) (u : ℝ) : V := p + (u - 1/2) • a + primitive u • (b - a)

theorem contDiff_curve (p a b : V) : ContDiff ℝ ∞ (curve p a b) :=
  (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).add
    (contDiff_primitive.smul contDiff_const)

theorem curve_of_nonpos (p a b : V) {u : ℝ} (hu : u ≤ 0) :
    curve p a b u = p + (u - 1/2) • a := by
  rw [curve, primitive_of_nonpos hu, zero_smul, add_zero]

theorem curve_of_one_le (p a b : V) {u : ℝ} (hu : 1 ≤ u) :
    curve p a b u = p + (u - 1/2) • b := by
  rw [curve, primitive_of_one_le hu, smul_sub]
  abel

theorem hasDerivAt_curve (p a b : V) (u : ℝ) :
    HasDerivAt (curve p a b) (a + Real.smoothTransition u • (b - a)) u := by
  unfold curve
  have h := (((hasDerivAt_id u).sub_const (1/2 : ℝ)).smul_const a).const_add p
  simpa only [Pi.add_def, id_eq, one_smul] using h.add ((hasDerivAt_primitive u).smul_const (b-a))

/-- Scalar height is obtained by taking the height of the vertex and both edge velocities. -/
theorem map_curve {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    (p a b : V) (u : ℝ) : L (curve p a b u) = curve (L p) (L a) (L b) u := by
  simp only [curve, map_add, map_smul, map_sub]

private theorem deriv_transition_pos {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < deriv Real.smoothTransition x := by
  have glue (u : ℝ) : HasDerivAt expNegInvGlue (u⁻¹^2 * expNegInvGlue u) u := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u
  have hr := (glue (1-x)).comp x ((hasDerivAt_id x).const_sub 1)
  have h := (glue x).div ((glue x).add hr) (Real.smoothTransition.pos_denom x).ne'
  rw [show deriv Real.smoothTransition x = _ from h.deriv]
  have hx' := expNegInvGlue.pos_of_pos hx.1
  have hy' := expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2)
  apply div_pos _ (sq_pos_of_pos (Real.smoothTransition.pos_denom _))
  dsimp
  nlinarith only [mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr hx.1)) hx') hy',
    mul_pos hx' (mul_pos (sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hx.2))) hy')]

private theorem deriv_height (p a b : ℝ) :
    deriv (curve p a b) = fun u ↦ a + Real.smoothTransition u * (b-a) :=
  funext fun u ↦ (hasDerivAt_curve p a b u).deriv

theorem deriv_deriv_height (p a b u : ℝ) :
    deriv (deriv (curve p a b)) u = deriv Real.smoothTransition u * (b-a) := by
  rw [deriv_height]
  have h := (Real.smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by decide) u).hasDerivAt
  exact ((h.mul_const (b-a)).const_add a).deriv

/-- Same-sign nonzero slopes give a rounded height with no critical point anywhere. -/
theorem deriv_height_ne_zero_of_same_sign (p : ℝ) {a b : ℝ}
    (h : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) (u : ℝ) : deriv (curve p a b) u ≠ 0 := by
  simp only [deriv_height]
  have hw := Real.smoothTransition.nonneg u
  have hc := sub_nonneg.mpr (Real.smoothTransition.le_one u)
  rcases hw.eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_mul, add_zero]
    exact h.elim (fun k ↦ k.1.ne') (fun k ↦ k.1.ne)
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ne_of_gt (by nlinarith only [mul_nonneg hc ha.le, mul_pos h₀ hb])
  · exact ne_of_lt (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hc ha.le,
      mul_neg_of_pos_of_neg h₀ hb])

/-- Opposite slopes give exactly one critical parameter. It lies strictly inside the
window and its second derivative has the sign of the outgoing slope minus the incoming one. -/
theorem exists_unique_height_critical (p : ℝ) {a b : ℝ}
    (h : (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a)) :
    ∃ u ∈ Ioo (0 : ℝ) 1, deriv (curve p a b) u = 0 ∧
      0 < deriv (deriv (curve p a b)) u * (b-a) ∧
      ∀ v, deriv (curve p a b) v = 0 → v = u := by
  let f := deriv (curve p a b)
  have fc : Continuous f := ((contDiff_curve p a b).continuous_deriv (by decide))
  have left {x : ℝ} (hx : x ≤ 0) : f x = a := by
    simp only [f, deriv_height, Real.smoothTransition.zero_of_nonpos hx, zero_mul, add_zero]
  have right {x : ℝ} (hx : 1 ≤ x) : f x = b := by
    simp only [f, deriv_height, Real.smoothTransition.one_of_one_le hx, one_mul]
    ring
  have interior' {x : ℝ} (hx : f x = 0) : x ∈ Ioo 0 1 := by
    constructor
    · by_contra! he
      rw [left he] at hx
      exact h.elim (fun k ↦ k.1.ne hx) (fun k ↦ k.2.ne' hx)
    · by_contra! he
      rw [right he] at hx
      exact h.elim (fun k ↦ k.2.ne' hx) (fun k ↦ k.1.ne hx)
  have exists_zero : ∃ x ∈ Icc (0:ℝ) 1, f x = 0 := by
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact intermediate_value_Icc zero_le_one fc.continuousOn
        (show 0 ∈ Icc (f 0) (f 1) by rw [left le_rfl, right le_rfl]; exact ⟨ha.le,hb.le⟩)
    · exact intermediate_value_Icc' zero_le_one fc.continuousOn
        (show 0 ∈ Icc (f 1) (f 0) by rw [left le_rfl, right le_rfl]; exact ⟨ha.le,hb.le⟩)
  obtain ⟨u,hu,zero⟩ := exists_zero
  have diff : b-a ≠ 0 := sub_ne_zero.mpr (h.elim
    (fun k ↦ (k.1.trans k.2).ne') (fun k ↦ (k.1.trans k.2).ne))
  have mono : StrictMonoOn Real.smoothTransition (Icc (0:ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) Real.smoothTransition.continuous.continuousOn
      (fun x hx ↦ deriv_transition_pos (by rwa [interior_Icc] at hx))
  refine ⟨u,interior' zero,zero,?_,?_⟩
  · rw [deriv_deriv_height, mul_assoc, ← sq]
    exact mul_pos (deriv_transition_pos (interior' zero)) (sq_pos_of_ne_zero diff)
  · intro v hv
    apply mono.injOn (Ioo_subset_Icc_self (interior' hv)) hu
    have eq := hv.trans zero.symm
    change deriv (curve p a b) v = deriv (curve p a b) u at eq
    rw [deriv_height] at eq
    exact mul_right_cancel₀ diff (add_left_cancel eq)

end

end Turaev94.RibbonGraphs.RoundedCorner
