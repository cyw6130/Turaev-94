/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Regular parameters for affine families of height velocities

The velocity of a tilted height, up to a positive factor, has the form
`f(t) + a*g(t) + b*h(t)`. Wherever a horizontal coefficient is nonzero,
the critical-point equation can be solved for one parameter. A multiple
zero gives a critical value of the resulting map between two planes.
The equal-dimensional Sard theorem makes these exceptional parameters null.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightTilt

open Filter MeasureTheory Set

private theorem ae_avoids_singular_image (F : ℝ × ℝ → ℝ × ℝ) :
    ∀ᵐ a : ℝ × ℝ, ∀ v, DifferentiableAt ℝ F v →
      fderiv ℝ F v (1, 0) = 0 → F v ≠ a := by
  let S := {v : ℝ × ℝ | DifferentiableAt ℝ F v ∧ fderiv ℝ F v (1, 0) = 0}
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  have null : volume (F '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (s := S) (f := F) (f' := fun v ↦ fderiv ℝ F v) (fun _ hv ↦ hv.1.hasFDerivAt.hasFDerivWithinAt)
    intro v hv
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    apply (LinearMap.ker (fderiv ℝ F v : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))).ne_bot_iff.mpr
    exact ⟨(1, 0), hv.2, fun eq ↦ one_ne_zero (congrArg Prod.fst eq)⟩
  filter_upwards [compl_mem_ae_iff.mpr null] with a ha v hd hker he
  exact ha ⟨v, ⟨hd, hker⟩, he⟩

private theorem ae_simple_zero_left (f g h : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) :
    ∀ᵐ a : ℝ × ℝ, ∀ t, g t ≠ 0 → f t + a.1 * g t + a.2 * h t = 0 →
      deriv f t + a.1 * deriv g t + a.2 * deriv h t ≠ 0 := by
  let F (v : ℝ × ℝ) := (-(f v.1 + v.2 * h v.1) / g v.1, v.2)
  filter_upwards [ae_avoids_singular_image F] with a ha t hgt hz hd
  let v := (t, a.2)
  have df : DifferentiableAt ℝ F v := by
    have hnum : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 + p.2 * h p.1) v := ((hf t).comp v differentiableAt_fst).add
      (differentiableAt_snd.mul ((hh t).comp v differentiableAt_fst))
    have hden : DifferentiableAt ℝ (g ∘ Prod.fst) v := (hg t).comp v differentiableAt_fst
    simpa only [F, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply, Pi.neg_apply, Function.comp_apply] using
      (hnum.neg.mul (hden.inv hgt)).prodMk differentiableAt_snd
  refine ha v df ?_ (Prod.ext ((div_eq_iff hgt).mpr (by linarith only [hz])) rfl)
  have hn : HasDerivAt (fun u ↦ -(f u + a.2 * h u)) (-(deriv f t + a.2 * deriv h t)) t :=
    ((hf t).hasDerivAt.add ((hh t).hasDerivAt.const_mul a.2)).neg
  have d := hn.fun_div (hg t).hasDerivAt hgt
  have dz : HasDerivAt (fun u ↦ -(f u + a.2 * h u) / g u) 0 t := by
    apply d.congr_deriv
    apply div_eq_zero_iff.mpr (Or.inl ?_)
    linear_combination (deriv g t) * hz - (g t) * hd
  have dc := df.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t a.2))
  exact dc.unique (dz.prodMk (hasDerivAt_const t a.2))

/-- Almost all pairs of coefficients give simple zeros at every parameter where
one of the two variable coefficients is nonzero. -/
theorem ae_simple_zeros (f g h : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) :
    ∀ᵐ a : ℝ × ℝ, ∀ t, (g t ≠ 0 ∨ h t ≠ 0) → f t + a.1 * g t + a.2 * h t = 0 →
      deriv f t + a.1 * deriv g t + a.2 * deriv h t ≠ 0 := by
  have swap : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
    Measure.measurePreserving_swap
  filter_upwards [ae_simple_zero_left f g h hf hg hh,
    swap.quasiMeasurePreserving.tendsto_ae.eventually (ae_simple_zero_left f h g hf hh hg)]
    with a hl hr
  intro t ht hz
  rcases ht with hgt | hht
  · exact hl t hgt hz
  · have he := hr t hht (by dsimp; linarith only [hz])
    dsimp at he
    intro hd
    exact he (by linarith only [hd])

/-- At a marked parameter with nonvanishing coefficient triple, the exceptional tilts
are contained in a line. This is the constant-coefficient case of the simple-zero theorem. -/
theorem ae_affine_ne_zero (u v w : ℝ) (h : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    ∀ᵐ a : ℝ × ℝ, u + a.1 * v + a.2 * w ≠ 0 := by
  by_cases hvw : v ≠ 0 ∨ w ≠ 0
  · filter_upwards [ae_simple_zeros (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ w)
      (differentiable_const _) (differentiable_const _) (differentiable_const _)] with a ha he
    exact ha 0 hvw he (by simp only [deriv_const, mul_zero, add_zero])
  · push Not at hvw
    obtain ⟨rfl, rfl⟩ := hvw
    simpa only [ne_eq, not_true_eq_false, or_self, or_false, mul_zero, add_zero,
      eventually_const] using h

end Turaev94.RibbonGraphs.HeightTilt
