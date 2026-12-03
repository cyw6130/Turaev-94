/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A smooth change of height relative to the boundary planes

In the interior of the slab, write height in the coordinate `log (z / (1 - z))`.
Adding a linear function of the two horizontal coordinates to this coordinate gives a tilt fixing both
boundary planes. In the original coordinates the tilt is fractional linear in
height and has an explicit inverse. Smooth extensions of both maps are defined
on the entire ambient space, as required by `AmbientIsotopy`.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

noncomputable section

namespace HeightTilt

/-- The homogeneous denominator of the change of height on the slab. -/
def denominator (u z : ℝ) := 1 - z + Real.exp u * z

theorem denominator_pos (u : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    0 < denominator u z := by
  rcases eq_or_lt_of_le hz.1 with h | h
  · simp [denominator, ← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hz.2) (mul_pos (Real.exp_pos _) h)

/-- Tilt height by adding `u` to the logarithm of its odds. Outside the slab,
smooth positive summands regularize the denominator of the ambient extension. -/
def height (u z : ℝ) : ℝ :=
  let d := denominator u z
  Real.exp u * z * d / (d ^ 2 + expNegInvGlue (-z) + expNegInvGlue (z - 1))

private theorem regularized_pos (u z : ℝ) :
    0 < denominator u z ^ 2 + expNegInvGlue (-z) + expNegInvGlue (z - 1) := by
  by_cases lo : z < 0
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (expNegInvGlue.pos_of_pos (neg_pos.mpr lo)))
      (expNegInvGlue.nonneg _)
  by_cases hi : 1 < z
  · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
      (expNegInvGlue.pos_of_pos (sub_pos.mpr hi))
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (denominator_pos u ⟨le_of_not_gt lo, le_of_not_gt hi⟩))
      (expNegInvGlue.nonneg _)) (expNegInvGlue.nonneg _)

theorem contDiff_height : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ height p.1 p.2) := by
  have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ denominator p.1 p.2) :=
    (contDiff_const.sub contDiff_snd).add ((Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd)
  exact (((Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd).mul hd).div
    (((hd.pow 2).add (expNegInvGlue.contDiff.comp contDiff_snd.neg)).add
      (expNegInvGlue.contDiff.comp (contDiff_snd.sub contDiff_const)))
    (fun p ↦ (regularized_pos p.1 p.2).ne')

theorem height_eq (u : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    height u z = Real.exp u * z / (1 - z + Real.exp u * z) := by
  have hd := (denominator_pos u hz).ne'
  rw [height, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hz.1),
    expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz.2), add_zero, add_zero]
  change _ = _ / denominator u z
  field_simp

theorem height_mem (u : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) : height u z ∈ Icc 0 1 := by
  rw [height_eq u hz]
  have hd := denominator_pos u hz
  exact ⟨div_nonneg (mul_nonneg (Real.exp_pos _).le hz.1) hd.le,
    (div_le_one hd).mpr (le_add_of_nonneg_left (sub_nonneg.mpr hz.2))⟩

theorem height_add (u v : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    height u (height v z) = height (u + v) z := by
  rw [height_eq u (height_mem v hz), height_eq v hz, height_eq (u + v) hz, Real.exp_add]
  have hd := (denominator_pos v hz).ne'
  unfold denominator at hd
  field_simp
  ring

theorem height_zero (u : ℝ) : height u 0 = 0 := by
  rw [height_eq u (left_mem_Icc.mpr zero_le_one)]
  simp

theorem height_one (u : ℝ) : height u 1 = 1 := by
  rw [height_eq u (right_mem_Icc.mpr zero_le_one)]
  simp

theorem zero_height {z : ℝ} (hz : z ∈ Icc 0 1) : height 0 z = z := by
  rw [height_eq 0 hz, Real.exp_zero, one_mul, sub_add_cancel, div_one]

/-- In the open slab, the logarithmic height coordinate turns the tilt into a translation. -/
theorem log_odds_height (u : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    Real.log (height u z / (1 - height u z)) = u + Real.log (z / (1 - z)) := by
  have hd := (denominator_pos u ⟨hz.1.le, hz.2.le⟩).ne'
  unfold denominator at hd
  have h1 := (sub_pos.mpr hz.2).ne'
  rw [height_eq u ⟨hz.1.le, hz.2.le⟩]
  have eq : Real.exp u * z / (1 - z + Real.exp u * z) /
      (1 - Real.exp u * z / (1 - z + Real.exp u * z)) = Real.exp u * (z / (1 - z)) := by
    rw [one_sub_div hd, div_div_div_cancel_right₀ hd]
    rw [show 1 - z + Real.exp u * z - Real.exp u * z = 1 - z from add_sub_cancel_right ..]
    ring
  rw [eq, Real.log_mul (Real.exp_ne_zero _) (div_ne_zero hz.1.ne' h1), Real.log_exp]

/-- The map of the ambient space at time given by the first coordinate. -/
def move (a : ℝ × ℝ) (p : ℝ × Space) : Space :=
  (p.2.1, p.2.2.1, height (p.1 * (a.1 * p.2.1 + a.2 * p.2.2.1)) p.2.2.2)

theorem contDiff_move (a : ℝ × ℝ) : ContDiff ℝ ∞ (move a) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hz : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ p.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact hx.prodMk (hy.prodMk (contDiff_height.comp
    ((contDiff_fst.mul ((contDiff_const.mul hx).add (contDiff_const.mul hy))).prodMk hz)))

/-- A jointly smooth isotopy of the slab, stationary on both boundary planes at all times. -/
def ambientIsotopy (a : ℝ × ℝ) : AmbientIsotopy where
  forward := move a
  backward p := move a (-p.1, p.2)
  smooth := contDiff_move a
  smooth_inv := (contDiff_move a).comp (contDiff_fst.neg.prodMk contDiff_snd)
  maps_slab _ _ _ hz := height_mem _ hz
  inv_maps_slab _ _ _ hz := height_mem _ hz
  left_inv t _ p hp := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [move, height_add _ _ hp, neg_mul, neg_add_cancel, zero_height hp]
  right_inv t _ p hp := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [move, height_add _ _ hp, neg_mul, add_neg_cancel, zero_height hp]
  start p hp := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [move, zero_mul, zero_height hp]
  fixed t _ p hp := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    rcases hp with h | h <;> simp only [move, h, height_zero, height_one]

theorem endpoint_apply (a : ℝ × ℝ) (p : Space) :
    (ambientIsotopy a).endpoint p = (p.1, p.2.1, height (a.1 * p.1 + a.2 * p.2.1) p.2.2) := by
  simp only [AmbientIsotopy.endpoint, ambientIsotopy, move, one_mul]

end HeightTilt

end

end Turaev94.RibbonGraphs
