/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.NormalConjugation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Inverse coordinates for the double exponential collar

The two changes of height are inverse on the slab and preserve its
interior. Both coordinates agree with the original height above the
outer edge. The inverse only needs to be differentiated at positive heights.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

/-- The smooth height coordinate used to flatten an ambient motion at the bottom plane. -/
noncomputable def collarDown (d z : ℝ) := collarHeight d (collarHeight d z)

/-- The inverse on nonnegative heights, with the boundary value fixed at zero. -/
noncomputable def collarUp {d : ℝ} (hd : 0 < d) (z : ℝ) :=
  let k := (exists_collarHeight_inverse hd).choose
  k (k z)

theorem collarDown_zero {d : ℝ} (hd : 0 < d) : collarDown d 0 = 0 := by
  simp [collarDown,collarHeight_inner hd (show (0:ℝ) ≤ d/2 by positivity)]

theorem collarUp_zero {d : ℝ} (hd : 0 < d) : collarUp hd 0 = 0 := by
  simp [collarUp,(exists_collarHeight_inverse hd).choose_spec.2.2]

theorem collarDown_nonpos {d z : ℝ} (hd : 0 < d) (hz : z ≤ 0) : collarDown d z = 0 := by
  simp [collarDown,collarHeight_inner hd (show z ≤ d/2 by linarith),expNegInvGlue.zero_of_nonpos hz,
    collarHeight_inner hd (show (0:ℝ) ≤ d/2 by positivity)]

theorem collarDown_outer {d z : ℝ} (hd : 0 < d) (hz : d ≤ z) : collarDown d z = z := by
  simp [collarDown,collarHeight_outer hd hz]

theorem smooth_collarDown (d : ℝ) : ContDiff ℝ ∞ (collarDown d) :=
  (contDiff_collarHeight d).comp (contDiff_collarHeight d)

theorem collarDown_strictMonoOn {d : ℝ} (hd : 0 < d) : StrictMonoOn (collarDown d) (Ici 0) := by
  have m : StrictMonoOn (collarHeight d) (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_collarHeight d).continuous.continuousOn (by
      intro z hz; rw [interior_Ici] at hz; exact collarHeight_deriv_pos hd hz)
  have zero : collarHeight d 0 = 0 := (collarHeight_inner hd (by positivity)).trans expNegInvGlue.zero
  apply m.comp m
  intro x hx
  change 0 ≤ collarHeight d x
  rw [← zero]
  exact m.monotoneOn le_rfl hx hx

theorem collarDown_pos {d z : ℝ} (hd : 0 < d) (hz : 0 < z) : 0 < collarDown d z := by
  rw [← collarDown_zero hd]
  exact collarDown_strictMonoOn hd le_rfl hz.le hz

theorem collarUp_pos {d z : ℝ} (hd : 0 < d) (hz : 0 < z) : 0 < collarUp hd z :=
  ((exists_collarHeight_inverse hd).choose_spec.1 _ ((exists_collarHeight_inverse hd).choose_spec.1 _ hz).1).1

theorem collarDown_up {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) : collarDown d (collarUp hd z) = z := by
  obtain rfl|hz := hz.eq_or_lt
  · rw [collarUp_zero hd,collarDown_zero hd]
  have spec := (exists_collarHeight_inverse hd).choose_spec.1
  dsimp only [collarDown,collarUp]
  rw [(spec _ (spec _ hz).1).2.1,(spec _ hz).2.1]

theorem collarUp_down {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) : collarUp hd (collarDown d z) = z := by
  obtain rfl|hz := hz.eq_or_lt
  · rw [collarDown_zero hd,collarUp_zero hd]
  have spec := (exists_collarHeight_inverse hd).choose_spec.2.1
  have pos : 0 < collarHeight d z := by
    by_contra! bad
    have zero : collarDown d z = 0 := (collarHeight_inner hd (show collarHeight d z ≤ d/2 by linarith)).trans
      (expNegInvGlue.zero_of_nonpos bad)
    exact (collarDown_pos hd hz).ne' zero
  dsimp only [collarUp,collarDown]
  rw [spec _ pos,spec _ hz]

theorem collarUp_outer {d z : ℝ} (hd : 0 < d) (hz : d ≤ z) : collarUp hd z = z := by
  simpa only [collarDown_outer hd hz] using collarUp_down hd (hd.le.trans hz)

theorem contDiffAt_collarUp {d z : ℝ} (hd : 0 < d) (hz : 0 < z) : ContDiffAt ℝ ∞ (collarUp hd) z :=
  let spec := (exists_collarHeight_inverse hd).choose_spec.1
  (spec _ (spec _ hz).1).2.2.comp z (spec _ hz).2.2

theorem collarDown_mem {d z : ℝ} (hd : 0 < d) (d1 : d ≤ 1) (hz : z ∈ Icc 0 1) :
    collarDown d z ∈ Icc 0 1 := by
  constructor
  · rw [← collarDown_zero hd]; exact (collarDown_strictMonoOn hd).monotoneOn le_rfl hz.1 hz.1
  · rw [← collarDown_outer hd d1]
    exact (collarDown_strictMonoOn hd).monotoneOn hz.1 zero_le_one hz.2

theorem collarUp_mem {d z : ℝ} (hd : 0 < d) (d1 : d ≤ 1) (hz : z ∈ Icc 0 1) :
    collarUp hd z ∈ Icc 0 1 := by
  have nonneg : 0 ≤ collarUp hd z := by
    obtain h|h := hz.1.eq_or_lt
    · rw [← h,collarUp_zero hd]
    · exact (collarUp_pos hd h).le
  refine ⟨nonneg,le_of_not_gt fun h ↦ ?_⟩
  have bad := collarDown_strictMonoOn hd zero_le_one nonneg h
  rw [collarDown_outer hd d1,collarDown_up hd hz.1] at bad
  exact hz.2.not_gt bad

end Turaev94.RibbonGraphs

