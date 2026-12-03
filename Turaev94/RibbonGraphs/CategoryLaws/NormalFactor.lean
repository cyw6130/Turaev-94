/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp

/-!
# Factoring the normal coordinate at a fixed boundary plane

Integrating the normal derivative along the segment from the plane gives
a smooth factor, including at height zero and jointly in the parameters.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set MeasureTheory Function
open scoped ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth division by the normal coordinate for a family which vanishes on the plane. -/
theorem exists_smooth_normal_factor (f : E × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (zero : ∀ x, f (x,0) = 0) :
    ∃ a : E × ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ p : E × ℝ, f p = p.2 * a p) ∧
      ∀ x, a (x,0) = fderiv ℝ f (x,0) (0,1) := by
  let g (p : E × ℝ) (s : ℝ) := fderiv ℝ f (p.1,s*p.2) (0,1)
  have D : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have G : ContDiff ℝ ∞ g.uncurry := by
    change ContDiff ℝ ∞ fun q : (E × ℝ) × ℝ ↦ fderiv ℝ f (q.1.1,q.2*q.1.2) (0,1)
    fun_prop
  let a (p : E × ℝ) := ∫ s in Ioc (0:ℝ) 1, g p s
  have ha : ContDiff ℝ ∞ a := ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    (measure_Ioc_lt_top.ne) G
  refine ⟨a,ha,?_,?_⟩
  · rintro ⟨x,z⟩
    let path (s : ℝ) := (x,s*z)
    have dh (s : ℝ) : HasDerivAt (f ∘ path) (z * g (x,z) s) s := by
      have dp : HasDerivAt path (0,z) s := by
        simpa only [id_eq,one_mul] using (hasDerivAt_const s x).prodMk ((hasDerivAt_id s).mul_const z)
      have h := ((hf.differentiable (by decide) (path s)).hasFDerivAt.comp_hasDerivAt s dp)
      have eq : z * g (x,z) s = (fderiv ℝ f (path s)) (0,z) := by
        change z * (fderiv ℝ f (x,s*z) (0,1)) = (fderiv ℝ f (x,s*z)) (0,z)
        simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one] using
          ((fderiv ℝ f (x,s*z)).map_smul z ((0,1) : E × ℝ)).symm
      exact eq ▸ h
    have cont : Continuous (fun s ↦ z * g (x,z) s) :=
      continuous_const.mul (G.continuous.comp (continuous_const.prodMk continuous_id))
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ dh s) (cont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul] at eq
    simpa [path,zero,a] using eq.symm
  · intro x
    simp [a,g]

end Turaev94.RibbonGraphs

