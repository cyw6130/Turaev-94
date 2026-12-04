/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deforming a moving coupon chart to its first-order jet

Rescale about the center of the parameter square. Integrating the spatial
Jacobian along a radial segment gives the smooth extension to scale zero.
At every scale in the unit interval the chart is an embedded rectangle.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Coupon

open Set MeasureTheory
open scoped ContDiff Interval

noncomputable section

/-- The center of the parameter square. -/
def chartCenter : ℝ × ℝ := (1 / 2, 1 / 2)

theorem chartCenter_mem_unitSquare : chartCenter ∈ unitSquare := by
  norm_num [chartCenter, unitSquare]

/-- Contract the square by a homothety fixing its center. -/
def contracted (r : ℝ) (p : ℝ × ℝ) := chartCenter + r • (p - chartCenter)

theorem contracted_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) {r : ℝ} (hr : r ∈ Icc 0 1) :
    contracted r p ∈ unitSquare := by
  have h := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).lineMap_mem chartCenter_mem_unitSquare hp hr
  simpa only [contracted, AffineMap.lineMap_apply_module', add_comm] using h

/-- The centered rescaling of a time-dependent coupon, including its affine jet at scale zero. -/
def rescaledChart (F : ℝ × (ℝ × ℝ) → Space) (t r : ℝ) (p : ℝ × ℝ) : Space :=
  F (t, chartCenter) + ∫ a in (0 : ℝ)..1,
    fderiv ℝ F (t, contracted (a*r) p) (0, p - chartCenter)

theorem contDiff_rescaledChart {F : ℝ × (ℝ × ℝ) → Space} (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ) ↦ rescaledChart F q.1 q.2.1 q.2.2) := by
  unfold rescaledChart
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply (hf.comp (contDiff_fst.prodMk contDiff_const)).add
  apply ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self (by simp)
  let args (q : (ℝ × ℝ × (ℝ × ℝ)) × ℝ) :=
    ((q.1.1, contracted (q.2*q.1.2.1) q.1.2.2), ((0 : ℝ), q.1.2.2 - chartCenter))
  have h : ContDiff ℝ ∞ args := by unfold args contracted; fun_prop
  exact (hf.contDiff_fderiv_apply (m := ∞) (by simp)).comp h

theorem rescaledChart_zero (F : ℝ × (ℝ × ℝ) → Space) (t : ℝ) (p : ℝ × ℝ) :
    rescaledChart F t 0 p = F (t, chartCenter) + fderiv ℝ F (t, chartCenter) (0, p - chartCenter) := by
  simp [rescaledChart, contracted]

theorem rescaledChart_of_ne_zero {F : ℝ × (ℝ × ℝ) → Space} (hf : ContDiff ℝ ∞ F)
    (t : ℝ) {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) :
    rescaledChart F t r p = F (t, chartCenter) + r⁻¹ • (F (t, contracted r p) - F (t, chartCenter)) := by
  let v := p - chartCenter
  let g (a : ℝ) := (t, contracted (a*r) p)
  have hd (a : ℝ) : HasDerivAt g (r • ((0, v) : ℝ × (ℝ × ℝ))) a := by
    have h := (hasDerivAt_const a chartCenter).add (((hasDerivAt_id a).mul_const r).smul_const v)
    simpa [g, contracted, v] using HasDerivAt.prodMk (hasDerivAt_const a t) h
  have hF (a : ℝ) := (hf.differentiable (by decide) (g a)).hasFDerivAt.comp_hasDerivAt a (hd a)
  have hc : Continuous (fun a ↦ fderiv ℝ F (g a) (r • ((0,v) : ℝ × (ℝ × ℝ)))) :=
    ((hf.continuous_fderiv (by simp)).comp (continuous_iff_continuousAt.mpr fun a ↦ (hd a).continuousAt)).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun a _ ↦ hF a) (hc.intervalIntegrable ..)
  simp only [map_smul, intervalIntegral.integral_smul, Function.comp_apply, g, one_mul,
    zero_mul, contracted, zero_smul, add_zero] at h
  unfold rescaledChart
  congr 1
  unfold contracted
  rw [← h, inv_smul_smul₀ hr]

theorem rescaledChart_one {F : ℝ × (ℝ × ℝ) → Space} (hf : ContDiff ℝ ∞ F) (t : ℝ) (p : ℝ × ℝ) :
    rescaledChart F t 1 p = F (t,p) := by
  simp [rescaledChart_of_ne_zero hf t one_ne_zero, contracted]

/-- Spatial differentiation of the rescaled chart samples the original Jacobian
at the contracted parameter, including at scale zero. -/
theorem fderiv_rescaledChart {F : ℝ × (ℝ × ℝ) → Space} (hf : ContDiff ℝ ∞ F)
    (t r : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (rescaledChart F t r) p = fderiv ℝ (fun x ↦ F (t,x)) (contracted r p) := by
  let A := fderiv ℝ F (t, chartCenter)
  by_cases hr : r = 0
  · subst r
    rw [funext (rescaledChart_zero F t)]
    have lin := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).prodMk
      ((hasFDerivAt_id p).sub_const chartCenter)
    have lhs := (A.hasFDerivAt.comp p lin).const_add (F (t, chartCenter))
    have rhs := (hf.differentiable (by decide) (t,chartCenter)).hasFDerivAt.comp chartCenter
      ((hasFDerivAt_const (𝕜 := ℝ) t chartCenter).prodMk (hasFDerivAt_id chartCenter))
    simp only [contracted, zero_smul, add_zero]
    exact lhs.fderiv.trans rhs.fderiv.symm
  · rw [funext (rescaledChart_of_ne_zero hf t hr)]
    let B := fderiv ℝ (fun x ↦ F (t,x)) (contracted r p)
    have hB : HasFDerivAt (fun x ↦ F (t,x)) B (contracted r p) :=
      ((hf.comp (contDiff_prodMk_right t)).differentiable (by decide) _).hasFDerivAt
    have harg := (((hasFDerivAt_id (𝕜 := ℝ) p).sub_const chartCenter).const_smul r).const_add chartCenter
    have h := (((hB.comp p harg).sub_const (F (t,chartCenter))).const_smul r⁻¹).const_add
      (F (t,chartCenter))
    refine h.fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    change r⁻¹ • B (r • v) = B v
    rw [map_smul, inv_smul_smul₀ hr]

/-- For an ambient isotopy acting on an embedded coupon the radial deformation
consists of embedded coupons all the way to its tangent parallelogram. -/
def rescaled (I : AmbientIsotopy) (P : Coupon) (hs : P.support ⊆ slab)
    (t r : ℝ) (ht : t ∈ Icc 0 1) (hr : r ∈ Icc 0 1) : Coupon := by
  let F (q : ℝ × (ℝ × ℝ)) := I.forward (q.1, P.param q.2)
  have hf : ContDiff ℝ ∞ F := I.smooth.comp (contDiff_fst.prodMk (P.smooth.comp contDiff_snd))
  let Q := (I.atTime t ht).mapCoupon P hs
  have eq (x : ℝ × ℝ) : Q.param x = F (t,x) := by
    change (I.atTime t ht).endpoint (P.param x) = _
    exact AmbientIsotopy.atTime_endpoint ..
  refine ⟨⟨⟨rescaledChart F t r, (contDiff_rescaledChart hf).comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)), ?_⟩, ?_⟩⟩
  · intro p hp
    rw [fderiv_rescaledChart hf, ← funext eq]
    exact Q.immersion _ (contracted_mem hp hr)
  · intro p hp q hq h
    change rescaledChart F t r p = rescaledChart F t r q at h
    by_cases hz : r = 0
    · subst r
      have h' := add_left_cancel ((rescaledChart_zero F t p).symm.trans
        (h.trans (rescaledChart_zero F t q)))
      have inj := Q.immersion chartCenter chartCenter_mem_unitSquare
      rw [funext eq] at inj
      have hd := (hf.differentiable (by decide) (t,chartCenter)).hasFDerivAt.comp chartCenter
        ((hasFDerivAt_const (𝕜 := ℝ) t chartCenter).prodMk (hasFDerivAt_id chartCenter))
      change Function.Injective (fderiv ℝ (F ∘ Prod.mk t) chartCenter) at inj
      rw [hd.fderiv] at inj
      exact sub_left_inj.mp (inj h')
    · rw [rescaledChart_of_ne_zero hf t hz, rescaledChart_of_ne_zero hf t hz] at h
      have h' := sub_left_inj.mp ((smul_right_injective _ (inv_ne_zero hz)) (add_left_cancel h))
      rw [← eq, ← eq] at h'
      have eql := Q.embedding (contracted_mem hp hr) (contracted_mem hq hr) h'
      exact sub_left_inj.mp ((smul_right_injective _ hz) (add_left_cancel eql))

end

end Turaev94.RibbonGraphs.Coupon
