/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainVelocity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straightening the longitudinal coordinate at a free base

Near the base use inward physical height divided by a common speed. Interpolate
with the old parameter farther into the strip. Choosing the speed above the
maximum inward derivative makes the interpolation strictly increasing on every
fiber, even when the original parametrization varies across the width.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

/-- A neighborhood of the bottom edge contains a uniform strip of positive width. -/
theorem exists_pos_strip_subset {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    (he : ∀ x ∈ Icc (0:ℝ) 1, (x,0) ∈ U) :
    ∃ d > 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) d, (x,t) ∈ U := by
  obtain ⟨V,W,_,hW,hV,h₀,h⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_singleton (x := (0:ℝ))) ho (by rintro ⟨x,t⟩ ⟨hx,rfl⟩; exact he x hx)
  obtain ⟨a,ha,haW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (h₀ (mem_singleton _)))
  refine ⟨a/2,half_pos ha,fun x hx t ht ↦ h ⟨hV hx,haW ?_⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  linarith [ht.2]

/-- For every sufficiently large speed, a smooth fiber parameter equals physical
depth divided by that speed on a strip and is unchanged on the far half of the
square. Its longitudinal derivative is positive everywhere on the square. -/
theorem exists_increasing_collar_parameter {h : ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ h)
    (h₀ : ∀ x ∈ Icc (0:ℝ) 1, h (x,0) = 0)
    (positive : ∀ x ∈ Icc (0:ℝ) 1, 0 < deriv (fun t ↦ h (x,t)) 0) :
    ∃ M > 0, ∀ c ≥ M, ∃ (f : ℝ × ℝ → ℝ) (d : ℝ), 0 < d ∧ ContDiff ℝ ∞ f ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, 0 < deriv (fun z ↦ f (x,z)) t) ∧
      (∀ x t : ℝ, t ≤ d → f (x,t) = h (x,t)/c) ∧
      ∀ x t : ℝ, 1/2 ≤ t → f (x,t) = t := by
  let dh (p : ℝ × ℝ) := fderiv ℝ h p (0,1)
  have slope (x t : ℝ) : HasDerivAt (fun z ↦ h (x,z)) (dh (x,t)) t :=
    ((hs.differentiable (by decide) (x,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
  have dc : Continuous dh := (hs.continuous_fderiv (by decide)).clm_apply continuous_const
  obtain ⟨a,ha,ha'⟩ := exists_pos_strip_subset (isOpen_lt continuous_const dc)
    (fun x hx ↦ (slope x 0).deriv ▸ positive x hx)
  have compact : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,_,hmax⟩ := compact.exists_isMaxOn
    (show unitSquare.Nonempty from ⟨(0,0),by norm_num [unitSquare]⟩) dc.continuousOn
  let M := max (dh p) 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨M,hM,fun c hc ↦ ?_⟩
  have cp := hM.trans_le hc
  let d := min (a/3) (1/8)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have da : d ≤ a/3 := min_le_left ..
  have d₁ : d ≤ 1/8 := min_le_right ..
  let b (t : ℝ) := Real.smoothTransition ((t-d)/d)
  have bs : ContDiff ℝ ∞ b := by dsimp [b]; fun_prop
  have blo (t : ℝ) (ht : t ≤ d) : b t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le)
  have bhi (t : ℝ) (ht : 2*d ≤ t) : b t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))
  have bm : Monotone b := Real.smoothTransition.monotone.comp
    (fun _ _ he ↦ div_le_div_of_nonneg_right (sub_le_sub_right he _) hd.le)
  let f (q : ℝ × ℝ) := h q/c + b q.2*(q.2-h q/c)
  refine ⟨f,d,hd,by dsimp [f]; fun_prop,?_,fun x t ht ↦ by simp [f,blo t ht],
    fun x t ht ↦ by simp [f,bhi t (by linarith)]⟩
  intro x hx t ht
  by_cases ht' : 2*d < t
  · have eq : (fun z ↦ f (x,z)) =ᶠ[𝓝 t] id := by
      filter_upwards [Ioi_mem_nhds ht'] with z hz
      simp [f,bhi z (show 2*d < z from hz).le]
    rw [eq.deriv_eq,deriv_id]; exact zero_lt_one
  have tbound : t ≤ 2*d := le_of_not_gt ht'
  have dpos : 0 < dh (x,t) := ha' x hx t ⟨ht.1,by linarith⟩
  have scale (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : dh (x,z) ≤ c :=
    (hmax ⟨hx,hz⟩).trans ((le_max_left ..).trans hc)
  have small : h (x,t)/c ≤ t := by
    have hc' : ContinuousOn (fun z ↦ h (x,z)) (Icc (0:ℝ) 1) := (hs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hd' : DifferentiableOn ℝ (fun z ↦ h (x,z)) (interior (Icc (0:ℝ) 1)) :=
      fun z _ ↦ (slope x z).differentiableAt.differentiableWithinAt
    have bound := (convex_Icc (0:ℝ) 1).image_sub_le_mul_sub_of_deriv_le hc' hd'
      (fun z hz ↦ (slope x z).deriv ▸ scale z (interior_subset hz))
      0 ⟨le_rfl,zero_le_one⟩ t ht ht.1
    apply (div_le_iff₀ cp).mpr
    simpa [h₀ x hx,mul_comm] using bound
  have H := (slope x t).div_const c
  have hderiv := H.add (((bs.differentiable (by decide) t).hasDerivAt).mul ((hasDerivAt_id t).sub H))
  rw [show deriv (fun z ↦ f (x,z)) t = _ from hderiv.deriv]
  have weight := Real.smoothTransition.nonneg ((t-d)/d)
  have weight' := Real.smoothTransition.le_one ((t-d)/d)
  change 0 ≤ b t at weight
  change b t ≤ 1 at weight'
  have correction := mul_nonneg (bm.deriv_nonneg (x := t)) (sub_nonneg.mpr small)
  have vpos := div_pos dpos cp
  change 0 < dh (x,t)/c + (deriv b t*(t-h (x,t)/c) + b t*(1-dh (x,t)/c))
  rcases weight.eq_or_lt with hzero|wpos
  · nlinarith [hzero]
  · nlinarith [mul_nonneg (sub_nonneg.mpr weight') vpos.le]

end Turaev94.RibbonGraphs
