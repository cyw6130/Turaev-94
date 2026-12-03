/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp

/-!
# A smooth height change flat at a boundary plane

The height coordinate is exponential near zero and agrees with the
original coordinate outside the chosen collar. On the positive half-line
it is invertible with smooth inverse.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

/-- An inward collar coordinate, extended by zero on negative heights. -/
noncomputable def collarHeight (d z : ℝ) : ℝ :=
  let θ := (Real.smoothTransition (2*z/d-1) : ℝ)
  (1-θ)*expNegInvGlue z + θ*z

theorem contDiff_collarHeight (d : ℝ) : ContDiff ℝ ∞ (collarHeight d) := by
  unfold collarHeight
  fun_prop (disch := positivity)

/-- The collar coordinate is exactly exponential in the inner half of the collar. -/
theorem collarHeight_inner {d z : ℝ} (hd : 0 < d) (hz : z ≤ d/2) :
    collarHeight d z = expNegInvGlue z := by
  simp [collarHeight, Real.smoothTransition.zero_of_nonpos
    (show 2*z/d-1 ≤ 0 from sub_nonpos.mpr ((div_le_one hd).mpr (by linarith)))]

theorem collarHeight_outer {d z : ℝ} (hd : 0 < d) (hz : d ≤ z) : collarHeight d z = z := by
  simp [collarHeight, Real.smoothTransition.one_of_one_le
    (show 1 ≤ 2*z/d-1 from by linarith [(le_div_iff₀ hd).mpr (show 2*d ≤ 2*z by linarith)])]

private theorem flat_le_height {z : ℝ} (hz : 0 < z) : expNegInvGlue z ≤ z := by
  rw [expNegInvGlue, ite_eq_right hz.not_ge,Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) hz).mpr (by linarith [Real.add_one_le_exp z⁻¹])

theorem collarHeight_deriv_pos {d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    0 < deriv (collarHeight d) z := by
  let θ (x : ℝ) := (Real.smoothTransition (2*x/d-1) : ℝ)
  have sθ : ContDiff ℝ ∞ θ := by dsimp [θ]; fun_prop
  have dθ := (sθ.differentiable (by decide) z).hasDerivAt
  have mon : Monotone θ := fun x y h ↦ Real.smoothTransition.monotone (by gcongr)
  have flat : HasDerivAt expNegInvGlue (Real.exp (-z⁻¹) * (z^2)⁻¹) z := by
    have h := ((hasDerivAt_inv hz.ne').neg.exp)
    simp only [Pi.neg_apply,neg_neg] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with x hx
    simp [expNegInvGlue,hx.not_ge]
  have eq := (((hasDerivAt_const z (1:ℝ)).sub dθ).mul flat).add (dθ.mul (hasDerivAt_id z))
  rw [show deriv (collarHeight d) z = _ from eq.deriv]
  have hp : 0 < Real.exp (-z⁻¹)*(z^2)⁻¹ := by positivity
  have ht : 0 ≤ θ z := Real.smoothTransition.nonneg _
  have ht' : θ z ≤ 1 := Real.smoothTransition.le_one _
  have p : 0 ≤ deriv θ z * (z-expNegInvGlue z) := mul_nonneg mon.deriv_nonneg (sub_nonneg.mpr (flat_le_height hz))
  by_cases h : θ z = 1
  · rw [h]; dsimp; nlinarith
  · have := mul_pos (sub_pos.mpr (lt_of_le_of_ne ht' h)) hp
    dsimp only [id_eq,Pi.sub_apply]
    nlinarith

/-- The collar height restricts to a smooth bijection on strictly positive heights. -/
theorem exists_collarHeight_inverse {d : ℝ} (hd : 0 < d) :
    ∃ k : ℝ → ℝ, (∀ z > 0, 0 < k z ∧ collarHeight d (k z) = z ∧ ContDiffAt ℝ ∞ k z) ∧
      (∀ z > 0, k (collarHeight d z) = z) ∧ k 0 = 0 := by
  have smooth := contDiff_collarHeight d
  have zero : collarHeight d 0 = 0 := (collarHeight_inner hd (by positivity)).trans expNegInvGlue.zero
  have mono : StrictMonoOn (collarHeight d) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) smooth.continuous.continuousOn (by
      intro z hz; rw [interior_Ici] at hz; exact collarHeight_deriv_pos hd hz)
  have pos {z : ℝ} (hz : 0 < z) : 0 < collarHeight d z :=
    zero ▸ mono (show 0 ∈ Ici (0:ℝ) from le_rfl) hz.le hz
  have ex (z : ℝ) (hz : 0 < z) : ∃ x > 0, collarHeight d x = z := by
    let b := max z d
    have hb : 0 ≤ b := hz.le.trans (le_max_left ..)
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc hb smooth.continuous.continuousOn
      (show z ∈ Icc (collarHeight d 0) (collarHeight d b) by
        rw [zero,collarHeight_outer hd (le_max_right ..)]; exact ⟨hz.le,le_max_left ..⟩)
    exact ⟨x,lt_of_le_of_ne hx.1 (fun h ↦ by rw [← h,zero] at eq; linarith),eq⟩
  let k (z : ℝ) := if h : 0 < z then (ex z h).choose else 0
  have inv (z : ℝ) (hz : 0 < z) : 0 < k z ∧ collarHeight d (k z) = z := by
    simpa [k,hz] using (ex z hz).choose_spec
  have left (z : ℝ) (hz : 0 < z) : k (collarHeight d z) = z :=
    mono.injOn (inv _ (pos hz)).1.le hz.le (inv _ (pos hz)).2
  refine ⟨k,fun z hz ↦ ⟨(inv z hz).1,(inv z hz).2,?_⟩,left,by simp [k]⟩
  obtain ⟨x,hx,rfl⟩ := ex z hz
  let iso := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (collarHeight_deriv_pos hd hx).ne')
  have df := (smooth.differentiable (by decide) x).hasDerivAt
  have der : HasFDerivAt (collarHeight d) iso.toContinuousLinearMap x := df
  apply (smooth.contDiffAt.to_localInverse der (by decide)).congr_of_eventuallyEq
  exact (smooth.contDiffAt.hasStrictFDerivAt der (by decide)).localInverse_unique
    ((lt_mem_nhds hx).mono fun _ h ↦ left _ h)

end Turaev94.RibbonGraphs

