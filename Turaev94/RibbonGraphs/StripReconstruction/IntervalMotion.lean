/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Turaev94.RibbonGraphs.RealizationProofs.SlicedAffineHeight
import Turaev94.RibbonGraphs.CategoryProofs.IdentityHeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Matching two interior height intervals

A strictly positive linear slope and three nondecreasing smooth steps
interpolate the four prescribed levels. This moves both bases of a coupon
by a single smooth ambient isotopy relative to the boundary planes.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function HeightShift
open scoped ContDiff

/-- Match both endpoints of two arbitrary nondegenerate interior intervals in the slab. -/
theorem exists_height_isotopy_of_intervals {a b c e : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hc : 0 < c) (hce : c < e) (he : e < 1) :
    ∃ (I : AmbientIsotopy) (f : ℝ → ℝ), Continuous f ∧ StrictMono f ∧ f a = c ∧ f b = e ∧
      ∀ p, I.endpoint p = (p.1, p.2.1, f p.2.2) := by
  let k := min c (min (e-c) (1-e))
  have hk : 0 < k := lt_min hc (lt_min (sub_pos.mpr hce) (sub_pos.mpr he))
  have k₁ : k ≤ c := min_le_left ..
  have k₂ : k ≤ e-c := (min_le_right ..).trans (min_le_left ..)
  have k₃ : k ≤ 1-e := (min_le_right ..).trans (min_le_right ..)
  let A := c-k*a
  let B := e-c-k*(b-a)
  let E := 1-e-k*(1-b)
  have hA : 0 ≤ A := sub_nonneg.mpr ((mul_le_of_le_one_right hk.le (hab.trans hb).le).trans k₁)
  have hB : 0 ≤ B := sub_nonneg.mpr ((mul_le_of_le_one_right hk.le (by linarith)).trans k₂)
  have hE : 0 ≤ E := sub_nonneg.mpr ((mul_le_of_le_one_right hk.le (by linarith)).trans k₃)
  let g (z : ℝ) := A*rise 0 a z + B*rise a b z + E*rise b 1 z
  let f (z : ℝ) := k*z + g z
  have smooth : ContDiff ℝ ∞ g :=
    ((contDiff_const.mul (smooth_rise 0 a)).add (contDiff_const.mul (smooth_rise a b))).add
      (contDiff_const.mul (smooth_rise b 1))
  have rise_mono {x y : ℝ} (h : x < y) : Monotone (rise x y) :=
    fun _ _ le ↦ Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right le _) (sub_pos.mpr h).le)
  have mono : Monotone g := fun _ _ le ↦ add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (rise_mono ha le) hA)
      (mul_le_mul_of_nonneg_left (rise_mono hab le) hB))
    (mul_le_mul_of_nonneg_left (rise_mono hb le) hE)
  have speed (z : ℝ) : 0 < deriv f z := by
    have hd := ((hasDerivAt_id z).const_mul k).add ((smooth.differentiable (by decide) z).hasDerivAt)
    rw [show deriv f z = k*1 + deriv g z from hd.deriv, mul_one]
    exact add_pos_of_pos_of_nonneg hk mono.deriv_nonneg
  have low {z : ℝ} (hz : z ≤ 0) : f z = k*z := by
    dsimp only [f,g]
    rw [rise_zero ha hz, rise_zero hab (hz.trans ha.le), rise_zero hb (hz.trans (ha.trans hab).le)]
    ring
  have high {z : ℝ} (hz : 1 ≤ z) : f z = k*z + (1-k) := by
    dsimp only [f,g,A,B,E]
    rw [rise_one ha ((hab.trans hb).le.trans hz), rise_one hab (hb.le.trans hz), rise_one hb hz]
    ring
  have sf : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_id).add smooth
  have onto : Surjective f := by
    intro y
    let l := min 0 (y/k)
    let u := max 1 ((y-(1-k))/k)
    have hl : f l ≤ y := by
      rw [low (min_le_left ..), mul_comm, ← le_div_iff₀ hk]
      exact min_le_right ..
    have hu : y ≤ f u := by
      rw [high (le_max_left ..), ← sub_le_iff_le_add, mul_comm, ← div_le_iff₀ hk]
      exact le_max_right ..
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc
      ((min_le_left ..).trans (zero_le_one.trans (le_max_left ..)) : l ≤ u)
      sf.continuous.continuousOn (show y ∈ Icc (f l) (f u) from ⟨hl,hu⟩)
    exact ⟨x, hx⟩
  obtain ⟨I, map⟩ := exists_height_isotopy_endpoint f sf speed onto (by rw [low le_rfl,mul_zero])
    (by rw [high le_rfl]; ring)
  refine ⟨I, f, sf.continuous, strictMono_of_deriv_pos speed, ?_, ?_, map⟩
  · dsimp only [f,g,A]
    rw [rise_one ha le_rfl, rise_zero hab le_rfl, rise_zero hb hab.le]
    ring
  · dsimp only [f,g,A,B]
    rw [rise_one ha hab.le, rise_one hab le_rfl, rise_zero hb le_rfl]
    ring

end Turaev94.RibbonGraphs
