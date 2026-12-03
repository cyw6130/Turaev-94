/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.IdentityHeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Reparametrizing the height of a three-layer stack

The two bracketings have layer widths (one quarter, one quarter, one half)
and (one half, one quarter, one quarter). Smoothing the slope changes inside
arbitrarily short collars realizes the three exact affine comparisons away
from the seams and fixes neighborhoods of both exterior planes pointwise.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Function Set intervalIntegral
open scoped ContDiff Interval

private noncomputable def primitive (a z : ℝ) : ℝ := ∫ y in 0..z, Real.smoothTransition (y/a)

private theorem dprimitive (a z : ℝ) :
    HasDerivAt (primitive a) (Real.smoothTransition (z/a)) z := by
  have hc : Continuous fun y : ℝ ↦ Real.smoothTransition (y/a) := by fun_prop
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt

private theorem smooth_primitive (a : ℝ) : ContDiff ℝ ∞ (primitive a) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun z ↦ (dprimitive a z).differentiableAt, ?_⟩
  rw [show deriv (primitive a) = _ from funext (fun z ↦ (dprimitive a z).deriv)]
  fun_prop

private theorem primitive_nonpos {a z : ℝ} (ha : 0 < a) (hz : z ≤ 0) : primitive a z = 0 := by
  calc
    _ = ∫ _ in (0:ℝ)..z, (0 : ℝ) := integral_congr (fun x hx ↦
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ((uIcc_of_ge hz) ▸ hx).2 ha.le))
    _ = 0 := by simp

private theorem primitive_ge {a z : ℝ} (ha : 0 < a) (hz : a ≤ z) :
    primitive a z = primitive a a + (z-a) := by
  have hc : Continuous fun y : ℝ ↦ Real.smoothTransition (y/a) := by fun_prop
  unfold primitive
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a z)]
  congr 1
  calc
    _ = ∫ _ in a..z, (1 : ℝ) := integral_congr (fun x hx ↦
      Real.smoothTransition.one_of_one_le ((one_le_div ha).2 (((uIcc_of_le hz) ▸ hx).1)))
    _ = _ := by simp

private noncomputable def ramp (a x : ℝ) : ℝ :=
  (x + primitive a x + primitive a (-x) + a - primitive a a)/2

private noncomputable def speed (a x : ℝ) : ℝ :=
  (1 + Real.smoothTransition (x/a) - Real.smoothTransition (-x/a))/2

private theorem ramp_smooth (a : ℝ) : ContDiff ℝ ∞ (ramp a) := by
  unfold ramp
  have := smooth_primitive a
  fun_prop

private theorem ramp_deriv (a x : ℝ) : HasDerivAt (ramp a) (speed a x) x := by
  have hd := (((((hasDerivAt_id x).add (dprimitive a x)).add ((dprimitive a (-x)).comp x
    (hasDerivAt_id x).neg)).add_const a).sub_const (primitive a a)).div_const 2
  have he : speed a x = (1 + Real.smoothTransition (x/a) + Real.smoothTransition (-x/a) * -1)/2 := by
    unfold speed
    ring
  rw [he]
  exact hd

private theorem speed_bounds (a x : ℝ) : speed a x ∈ Icc (0:ℝ) 1 := by
  unfold speed
  constructor <;> linarith [Real.smoothTransition.le_one (x/a), Real.smoothTransition.le_one (-x/a),
    Real.smoothTransition.nonneg (x/a), Real.smoothTransition.nonneg (-x/a)]

private theorem speed_mono {a : ℝ} (ha : 0 < a) : Monotone (speed a) := by
  intro x y h
  have lo := Real.smoothTransition.monotone (div_le_div_of_nonneg_right h ha.le)
  have hi := Real.smoothTransition.monotone (div_le_div_of_nonneg_right (neg_le_neg h) ha.le)
  dsimp only [speed]
  linarith

private theorem ramp_lo {a x : ℝ} (ha : 0 < a) (hx : x ≤ -a) : ramp a x = 0 := by
  rw [ramp, primitive_nonpos ha (by linarith), primitive_ge ha (show a ≤ -x by linarith)]
  ring

private theorem ramp_hi {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) : ramp a x = x := by
  rw [ramp, primitive_ge ha hx, primitive_nonpos ha (show -x ≤ 0 by linarith)]
  ring

/-- For the two bracketings of a triple stack, there is a single relative height isotopy
whose endpoint is the prescribed affine change on every layer away from its collars. -/
theorem exists_associativity_height {d : ℝ} (hd : 0 < d) (hd' : d < 1/32) :
    ∃ (I : AmbientIsotopy) (f : ℝ → ℝ),
      (∀ p : Space, I.endpoint p = (p.1,p.2.1,f p.2.2)) ∧ StrictMono f ∧ Surjective f ∧
      (∀ z, z ≤ d/2 ∨ 1-d/2 ≤ z → f z = z) ∧
      (∀ z ∈ Icc (3*d) (1/4-d), f z = 2*z) ∧
      (∀ z ∈ Icc (1/4+d) (1/2-d), f z = z+1/4) ∧
      (∀ z ∈ Icc (1/2+d) (1-4*d), f z = z/2+1/2) := by
  let a := d/4
  have ha : 0 < a := by dsimp [a]; positivity
  let R (c z : ℝ) := ramp a (z-c)
  let f (z : ℝ) := z + 2*R d z - R (2*d) z - R (1/4) z - R (1/2) z/2 -
    R (1-3*d) z/4 + 3*R (1-d) z/4
  have hr (c : ℝ) : ContDiff ℝ ∞ (R c) := (ramp_smooth a).comp (contDiff_id.sub contDiff_const)
  have smooth : ContDiff ℝ ∞ f := by dsimp only [f]; fun_prop
  have der (c z : ℝ) : HasDerivAt (R c) (speed a (z-c)) z := by
    have step := (ramp_deriv a (z-c)).comp z ((hasDerivAt_id z).sub_const c)
    rw [mul_one] at step
    exact step
  have pos (z : ℝ) : 0 < deriv f z := by
    have df := ((((((hasDerivAt_id z).add ((der d z).const_mul 2)).sub (der (2*d) z)).sub
      (der (1/4) z)).sub ((der (1/2) z).div_const 2)).sub ((der (1-3*d) z).div_const 4)).add
      (((der (1-d) z).const_mul 3).div_const 4)
    rw [show deriv f z = _ from df.deriv]
    linarith [(speed_mono ha (show z-2*d ≤ z-d by linarith)), (speed_mono ha (show z-1/4 ≤ z-d by linarith)),
      (speed_bounds a (z-1/2)).2, (speed_bounds a (z-(1-3*d))).2, (speed_bounds a (z-(1-d))).1]
  have lo (c z : ℝ) (h : z-c ≤ -(d/4)) : R c z = 0 := ramp_lo ha h
  have hi (c z : ℝ) (h : d/4 ≤ z-c) : R c z = z-c := ramp_hi ha h
  have exterior (z : ℝ) (hz : z ≤ d/2 ∨ 1-d/2 ≤ z) : f z = z := by
    rcases hz with hz|hz
    · dsimp only [f]
      rw [lo d z (by linarith), lo (2*d) z (by linarith), lo (1/4) z (by linarith),
        lo (1/2) z (by linarith), lo (1-3*d) z (by linarith), lo (1-d) z (by linarith)]
      ring
    · dsimp only [f]
      rw [hi d z (by linarith), hi (2*d) z (by linarith), hi (1/4) z (by linarith),
        hi (1/2) z (by linarith), hi (1-3*d) z (by linarith), hi (1-d) z (by linarith)]
      ring
  have surj : Surjective f := by
    intro y
    let l := min 0 y
    let u := max 1 y
    have hl := exterior l (Or.inl ((min_le_left ..).trans (by linarith)))
    have hu := exterior u (Or.inr ((show 1-d/2 ≤ 1 by linarith).trans (le_max_left ..)))
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc (show l ≤ u from (min_le_right ..).trans (le_max_right ..))
      smooth.continuous.continuousOn (show y ∈ Icc (f l) (f u) by rw [hl,hu]; exact ⟨min_le_right ..,le_max_right ..⟩)
    exact ⟨z,hz⟩
  obtain ⟨I,hI⟩ := exists_height_isotopy_endpoint f smooth pos surj (exterior 0 (.inl (by linarith)))
    (exterior 1 (.inr (by linarith)))
  refine ⟨I,f,hI,strictMono_of_deriv_pos pos,surj,exterior,?_,?_,?_⟩
  · rintro z ⟨hz,hz'⟩
    dsimp only [f]
    rw [hi d z (by linarith), hi (2*d) z (by linarith), lo (1/4) z (by linarith),
      lo (1/2) z (by linarith), lo (1-3*d) z (by linarith), lo (1-d) z (by linarith)]
    ring
  · rintro z ⟨hz,hz'⟩
    dsimp only [f]
    rw [hi d z (by linarith), hi (2*d) z (by linarith), hi (1/4) z (by linarith),
      lo (1/2) z (by linarith), lo (1-3*d) z (by linarith), lo (1-d) z (by linarith)]
    ring
  · rintro z ⟨hz,hz'⟩
    dsimp only [f]
    rw [hi d z (by linarith), hi (2*d) z (by linarith), hi (1/4) z (by linarith),
      hi (1/2) z (by linarith), lo (1-3*d) z (by linarith), lo (1-d) z (by linarith)]
    ring

end Turaev94.RibbonGraphs
