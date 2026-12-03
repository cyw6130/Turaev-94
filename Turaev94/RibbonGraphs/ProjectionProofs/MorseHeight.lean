/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.HeightIsotopy
public import Turaev94.RibbonGraphs.ProjectionProofs.RegularParameters
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Morse heights under a slab isotopy

At an interior point of a space curve, changing logarithmic height by a linear
function of the horizontal coordinates multiplies the new vertical velocity by
a positive factor relative to an affine expression in the two tilt parameters.
Sard's theorem applied to this expression gives nondegenerate critical points
simultaneously along the whole immersed part of the curve.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightTilt

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

/-- Positive vertical factor in the differentiated fractional linear map. -/
def factor (u z : ℝ) := Real.exp u / (denominator u z) ^ 2

theorem factor_pos (u : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) : 0 < factor u z :=
  div_pos (Real.exp_pos _) (sq_pos_of_pos (denominator_pos u hz))

private theorem hasDerivAt_ratio {u z : ℝ → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (hz : DifferentiableAt ℝ z t) (ht : z t ∈ Icc 0 1) :
    HasDerivAt (fun v ↦ Real.exp (u v) * z v / denominator (u v) (z v))
      (factor (u t) (z t) * (deriv z t + z t * (1 - z t) * deriv u t)) t := by
  have hn := hu.hasDerivAt.exp.mul hz.hasDerivAt
  have hden := (hz.hasDerivAt.const_sub 1).add hn
  apply (hn.div hden (denominator_pos _ ht).ne').congr_deriv
  simp only [Pi.mul_apply, Pi.add_apply]
  unfold factor denominator
  ring

/-- The velocity formula on a curve in the closed slab, including one-sided endpoints. -/
theorem deriv_height_of_mapsTo {u z : ℝ → ℝ} {t : ℝ} {s : Set ℝ}
    (hu : DifferentiableAt ℝ u t) (hz : DifferentiableAt ℝ z t) (ht : t ∈ s)
    (hs : UniqueDiffWithinAt ℝ s t) (hm : MapsTo z s (Icc 0 1)) :
    deriv (fun v ↦ height (u v) (z v)) t =
      factor (u t) (z t) * (deriv z t + z t * (1 - z t) * deriv u t) := by
  have hd := (hasDerivAt_ratio hu hz (hm ht)).hasDerivWithinAt.congr_of_mem
    (fun v hv ↦ height_eq (u v) (hm hv)) ht
  have dc := (contDiff_height.differentiable (by decide) _).comp t (hu.prodMk hz)
  exact (dc.hasDerivAt.hasDerivWithinAt.derivWithin hs).symm.trans (hd.derivWithin hs)

private theorem deriv_comp_height {u z : ℝ → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (hz : DifferentiableAt ℝ z t) (ht : z t ∈ Ioo 0 1) :
    deriv (fun v ↦ height (u v) (z v)) t =
      factor (u t) (z t) * (deriv z t + z t * (1 - z t) * deriv u t) := by
  have he : (fun v ↦ height (u v) (z v)) =ᶠ[𝓝 t]
      fun v ↦ Real.exp (u v) * z v / denominator (u v) (z v) := by
    filter_upwards [hz.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with v hv
    exact height_eq _ ⟨hv.1.le, hv.2.le⟩
  exact he.deriv_eq.trans (hasDerivAt_ratio hu hz ⟨ht.1.le, ht.2.le⟩).deriv

private theorem differentiableAt_factor {u z : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hz : DifferentiableAt ℝ z t) (ht : z t ∈ Ioo 0 1) :
    DifferentiableAt ℝ (fun v ↦ factor (u v) (z v)) t := by
  have hd : 0 < denominator (u t) (z t) :=
    add_pos (sub_pos.mpr ht.2) (mul_pos (Real.exp_pos _) ht.1)
  exact hu.exp.div (((hz.const_sub 1).add (hu.exp.mul hz)).pow 2) (pow_ne_zero _ hd.ne')

/-- For almost every tilt, the interior critical points on a smooth space curve are
Morse at every regular parameter. No assumption on its initial planar projection is needed. -/
theorem ae_height_critical_nondegenerate (x y z : ℝ → ℝ) (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) :
    ∀ᵐ a : ℝ × ℝ, ∀ t, z t ∈ Ioo 0 1 →
      (deriv x t ≠ 0 ∨ deriv y t ≠ 0 ∨ deriv z t ≠ 0) →
      let H := fun v ↦ height (a.1 * x v + a.2 * y v) (z v)
      deriv H t = 0 → deriv (deriv H) t ≠ 0 := by
  let f := deriv z
  let width v := z v * (1 - z v)
  let g v := width v * deriv x v
  let h v := width v * deriv y v
  have diff (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) : Differentiable ℝ (deriv k) :=
    (contDiff_infty_iff_deriv.mp hk).2.differentiable (by decide)
  have zd := hz.differentiable (by decide)
  have wd : Differentiable ℝ width := zd.mul (zd.const_sub 1)
  have fd : Differentiable ℝ f := diff z hz
  have gd : Differentiable ℝ g := wd.mul (diff x hx)
  have hd : Differentiable ℝ h := wd.mul (diff y hy)
  filter_upwards [ae_simple_zeros f g h fd gd hd] with a ha t ht hr
  let u v := a.1 * x v + a.2 * y v
  let H v := height (u v) (z v)
  let V v := f v + a.1 * g v + a.2 * h v
  have du (v : ℝ) : HasDerivAt u (a.1 * deriv x v + a.2 * deriv y v) v :=
    (((hx.differentiable (by decide) v).hasDerivAt.const_mul a.1).add
      ((hy.differentiable (by decide) v).hasDerivAt.const_mul a.2))
  have eq (v : ℝ) (hv : z v ∈ Ioo 0 1) : deriv H v = factor (u v) (z v) * V v := by
    rw [show deriv H v = _ from deriv_comp_height (du v).differentiableAt (zd v) hv, (du v).deriv]
    dsimp [V, f, g, h, width]
    ring
  change deriv H t = 0 → deriv (deriv H) t ≠ 0
  intro critical
  have positive := factor_pos (u t) ⟨ht.1.le, ht.2.le⟩
  have zero : V t = 0 :=
    (mul_eq_zero.mp ((eq t ht).symm.trans critical)).resolve_left positive.ne'
  have hw : width t ≠ 0 := mul_ne_zero ht.1.ne' (sub_pos.mpr ht.2).ne'
  have horiz : g t ≠ 0 ∨ h t ≠ 0 := by
    by_contra! hn
    have dx := (mul_eq_zero.mp hn.1).resolve_left hw
    have dy := (mul_eq_zero.mp hn.2).resolve_left hw
    have dz : deriv z t = 0 := by simpa only [V, hn.1, hn.2, mul_zero, add_zero] using zero
    exact hr.elim (fun n ↦ n dx) (fun n ↦ n.elim (fun m ↦ m dy) (fun m ↦ m dz))
  have dv := (((fd t).hasDerivAt.add ((gd t).hasDerivAt.const_mul a.1)).add
    ((hd t).hasDerivAt.const_mul a.2))
  have dfac := (differentiableAt_factor (du t).differentiableAt (zd t) ht).hasDerivAt
  have near : deriv H =ᶠ[𝓝 t] fun v ↦ factor (u v) (z v) * V v := by
    filter_upwards [(zd t).continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with v hv
    exact eq v hv
  have second := (dfac.fun_mul (show HasDerivAt V _ t from dv)).deriv
  rw [near.deriv_eq, second, zero, mul_zero, zero_add]
  exact mul_ne_zero positive.ne' (ha t horiz zero)

end

end Turaev94.RibbonGraphs.HeightTilt
