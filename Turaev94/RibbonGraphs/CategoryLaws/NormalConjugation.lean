/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.FlatCollar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth gluing of conjugated normal coordinates

Conjugating twice by an exponential collar makes the normal displacement
extend smoothly by the identity on the other side of the boundary plane.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem flat_div {z a : ℝ} (hz : 0 < z) (ha : 0 < a) (hb : 0 < 1-z*Real.log a) :
    expNegInvGlue (z/(1-z*Real.log a)) = expNegInvGlue z * a := by
  simp only [expNegInvGlue,ite_eq_right (div_pos hz hb).not_ge,ite_eq_right hz.not_ge]
  rw [show -(z/(1-z*Real.log a))⁻¹ = -z⁻¹+Real.log a by field_simp; ring, Real.exp_add,Real.exp_log ha]

/-- The identity extension of the twice-conjugated height is smooth at the plane.
The original normal coordinate is written as its input height times a smooth factor. -/
theorem contDiffAt_conjugate_collar_zero {d : ℝ} (hd : 0 < d) {k : ℝ → ℝ}
    (left : ∀ z > 0, k (collarHeight d z) = z)
    {a : E × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (x : E) (pos : 0 < a (x,0)) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ ↦ if 0 < p.2 then
      let v := collarHeight d (collarHeight d p.2)
      k (k (v*a (p.1,v))) else p.2) (x,0) := by
  let w (p : E × ℝ) := expNegInvGlue p.2
  let v (p : E × ℝ) := expNegInvGlue (w p)
  let A (p : E × ℝ) := a (p.1,v p)
  let B (p : E × ℝ) := 1-w p * Real.log (A p)
  let D (p : E × ℝ) := 1-p.2 * Real.log ((B p)⁻¹)
  let hi (p : E × ℝ) := p.2/D p
  let mid (p : E × ℝ) := w p/B p
  have hw : ContDiff ℝ ∞ w := expNegInvGlue.contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ∞ v := expNegInvGlue.contDiff.comp hw
  have sA : ContDiff ℝ ∞ A := ha.comp (contDiff_fst.prodMk hv)
  have Apos : 0 < A (x,0) := by simpa [A,v,w] using pos
  have sB : ContDiffAt ℝ ∞ B (x,0) :=
    contDiffAt_const.sub (hw.contDiffAt.mul (sA.contDiffAt.log Apos.ne'))
  have B0 : B (x,0) = 1 := by simp [B,w]
  have sD : ContDiffAt ℝ ∞ D (x,0) :=
    contDiffAt_const.sub (contDiffAt_snd.mul ((sB.inv (by rw [B0]; norm_num)).log (by change (B (x,0))⁻¹ ≠ 0; rw [B0]; norm_num)))
  have D0 : D (x,0) = 1 := by simp [D]
  have shi : ContDiffAt ℝ ∞ hi (x,0) := contDiffAt_snd.div sD (by rw [D0]; norm_num)
  have smid : ContDiffAt ℝ ∞ mid (x,0) := hw.contDiffAt.div sB (by rw [B0]; norm_num)
  have near (f : E × ℝ → ℝ) (cf : ContinuousAt f (x,0)) (zf : f (x,0) = 0) :
      ∀ᶠ p in 𝓝 (x,0), f p < d/2 :=
    cf.eventually_lt continuousAt_const (by rw [zf]; positivity)
  apply shi.congr_of_eventuallyEq
  filter_upwards [near Prod.snd continuous_snd.continuousAt rfl,near w hw.continuous.continuousAt (by simp [w]),
    near hi shi.continuousAt (by simp [hi]),near mid smid.continuousAt (by simp [mid,w]),
    continuousAt_const.eventually_lt sA.continuous.continuousAt Apos,
    continuousAt_const.eventually_lt sB.continuousAt (show 0 < B (x,0) by rw [B0]; norm_num),
    continuousAt_const.eventually_lt sD.continuousAt (show 0 < D (x,0) by rw [D0]; norm_num)]
      with p hz hw' hh hm ap bp dp
  by_cases zp : 0 < p.2
  · simp only [zp,ite_true]
    have wp : 0 < w p := expNegInvGlue.pos_of_pos zp
    have h₁ : collarHeight d (hi p) = mid p := by
      rw [collarHeight_inner hd hh.le,show expNegInvGlue (hi p) = _ from flat_div zp (inv_pos.mpr bp) dp]
      exact (div_eq_mul_inv ..).symm
    have h₂ : collarHeight d (mid p) = v p*A p := by
      rw [collarHeight_inner hd hm.le]; exact flat_div wp ap bp
    rw [collarHeight_inner hd hz.le,collarHeight_inner hd hw'.le]
    change k (k (v p*A p)) = hi p
    rw [← h₂,left (mid p) (div_pos wp bp),← h₁,left (hi p) (div_pos zp dp)]
  · simp only [zp,ite_false]
    have zw : w p = 0 := expNegInvGlue.zero_of_nonpos (not_lt.mp zp)
    simp [hi,D,B,zw]

end Turaev94.RibbonGraphs

