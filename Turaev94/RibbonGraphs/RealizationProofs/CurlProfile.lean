/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlCritical
public import Turaev94.RibbonGraphs.RealizationProofs.CurlSurface
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The height profile of a blackboard curl

The projected cores for the two signs agree. The lower parameter of the unique
double point lies on the first increasing branch, before the height maximum.
The upper parameter is its reflection in the midpoint.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl

open Set Filter
open scoped ContDiff Topology

noncomputable section

/-- Horizontal coordinate common to the two signed curls. -/
def coreX (R t : ℝ) := 1-R+R*Twist.cosine 1 t

/-- Vertical coordinate common to the two signed curls. -/
def coreZ (R t : ℝ) := HeightShift.height (R*Twist.sine 1 t) t

theorem param_core_pos (R t : ℝ) :
    param 1 R (1/2,t) = (coreX R t,R*Twist.sine 1 t,coreZ R t) := by
  norm_num [param,coreX,coreZ,Twist.radius]

theorem param_core_neg (R t : ℝ) :
    param (-1) R (1/2,t) = (coreX R t,-(R*Twist.sine 1 t),coreZ R t) := by
  have h : Twist.angle (-1) t = -Twist.angle 1 t := by simp [Twist.angle]
  norm_num [param,coreX,coreZ,Twist.radius,Twist.sine,Twist.cosine,h]

theorem coreX_reflect (R t : ℝ) : coreX R (1-t) = coreX R t := by rw [coreX,cosine_one_reflect]; rfl

theorem coreZ_reflect (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) : coreZ R (1-t) = 1-coreZ R t := by
  have hr : 1-t ∈ Icc 0 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  unfold coreZ
  rw [sine_one_reflect,mul_neg,HeightShift.height_eq hr,HeightShift.height_eq ht,Real.exp_neg]
  have he := Real.exp_pos (R*Twist.sine 1 t)
  have hd : 0 < Real.exp (R*Twist.sine 1 t)*t+(1-t) := by
    rcases eq_or_lt_of_le ht.1 with h|h
    · simp [← h]
    · exact add_pos_of_pos_of_nonneg (mul_pos he h) (sub_nonneg.mpr ht.2)
  rw [sub_sub_cancel]
  generalize Real.exp (R*Twist.sine 1 t) = a at *
  have hd' : 1-t+a*t ≠ 0 := by linarith
  have hd'' : a⁻¹*(1-t)+t ≠ 0 := by
    intro h
    field_simp [he.ne'] at h
    linarith
  field_simp [hd.ne',hd',hd'',he.ne']
  ring

theorem coreZ_half (R : ℝ) : coreZ R (1/2) = 1/2 := by
  have h := coreZ_reflect R (t := 1/2) (by constructor <;> norm_num)
  rw [show 1-(1/2:ℝ) = 1/2 by norm_num] at h
  linarith

theorem coreZ_collar (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) (hc : t ≤ 1/4 ∨ 3/4 ≤ t) :
    coreZ R t = t := by
  simp only [coreZ,(Twist.boundary_angle 1 hc).2,mul_zero,HeightShift.height_zero ht]

theorem smooth_coreZ (R : ℝ) : ContDiff ℝ ∞ (coreZ R) :=
  HeightShift.contDiff_height.comp ((contDiff_const.mul (Twist.smooth_sine 1)).prodMk contDiff_id)

private def multiplier (R t : ℝ) :=
  Real.exp (R*Twist.sine 1 t) / (Real.exp (R*Twist.sine 1 t)*t+(1-t))^2

private theorem denom_pos (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < Real.exp (R*Twist.sine 1 t)*t+(1-t) := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · simp [← h]
  · exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) h) (sub_nonneg.mpr ht.2)

private theorem multiplier_pos (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < multiplier R t :=
  div_pos (Real.exp_pos _) (sq_pos_of_pos (denom_pos _ ht))

private theorem deriv_coreZ (R : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    deriv (coreZ R) t = multiplier R t * (1+R*slopeFactor t) := by
  have hk := (((Twist.smooth_sine 1).differentiable (by decide) t).hasDerivAt.const_mul R).hasFDerivAt
  have h := (HeightShift.hasFDerivAt_height hk (hasFDerivAt_id t) ht).hasDerivAt.deriv
  change deriv (coreZ R) t = _ at h
  rw [h]
  simp [multiplier,slopeFactor]
  ring

theorem slopeFactor_reflect (t : ℝ) : slopeFactor (1-t) = slopeFactor t := by
  have h := congrArg (fun f : ℝ → ℝ ↦ deriv f t) (funext sine_one_reflect)
  change deriv (fun x ↦ Twist.sine 1 (1-x)) t = deriv (fun x ↦ -Twist.sine 1 x) t at h
  rw [deriv_comp_const_sub,deriv.fun_neg,neg_inj] at h
  rw [slopeFactor,h,sub_sub_cancel,slopeFactor]
  ring

private theorem deriv_coreZ_reflect (R : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv (coreZ R) (1-t) = deriv (coreZ R) t := by
  have he : (fun x ↦ coreZ R (1-x)) =ᶠ[𝓝 t] (fun x ↦ 1-coreZ R x) :=
    by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using coreZ_reflect R (Ioo_subset_Icc_self hx)
  simpa only [deriv_comp_const_sub,deriv_const_sub,neg_inj] using he.deriv_eq

private theorem secondDeriv_coreZ_reflect (R : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv (deriv (coreZ R)) (1-t) = -deriv (deriv (coreZ R)) t := by
  have he : (fun x ↦ deriv (coreZ R) (1-x)) =ᶠ[𝓝 t] deriv (coreZ R) :=
    by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using deriv_coreZ_reflect R hx
  have h := he.deriv_eq
  rw [deriv_comp_const_sub] at h
  linarith

private theorem secondDeriv_coreZ_critical {R t : ℝ} (ht : t ∈ Ioo 0 1)
    (hc : 1+R*slopeFactor t = 0) :
    deriv (deriv (coreZ R)) t = multiplier R t * (R*deriv slopeFactor t) := by
  have he : deriv (coreZ R) =ᶠ[𝓝 t] (fun z ↦ multiplier R z * (1+R*slopeFactor z)) :=
    by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz using deriv_coreZ R (Ioo_subset_Icc_self hz)
  have hd := (denom_pos R (Ioo_subset_Icc_self ht)).ne'
  have hs := (Twist.smooth_sine 1).differentiable (by decide) t
  have hm : DifferentiableAt ℝ (multiplier R) t := by
    unfold multiplier
    fun_prop (disch := first | assumption | exact pow_ne_zero _ hd)
  have hf := (((smooth_slopeFactor.differentiable (by decide) t).hasDerivAt.const_mul R).const_add 1)
  rw [he.deriv_eq]
  change deriv (multiplier R * fun z ↦ 1+R*slopeFactor z) t = _
  rw [(hm.hasDerivAt.mul hf).deriv]
  rw [hc]
  ring

/-- Critical parameters with derivative signs throughout the closed core domain. -/
structure Profile (R : ℝ) where
  peak : ℝ
  peak_mem : peak ∈ Ioo (1/4) (1/2)
  peak_zero : deriv (coreZ R) peak = 0
  valley_zero : deriv (coreZ R) (1-peak) = 0
  peak_second : deriv (deriv (coreZ R)) peak < 0
  valley_second : 0 < deriv (deriv (coreZ R)) (1-peak)
  bottom_pos : ∀ t ∈ Ico 0 peak, 0 < deriv (coreZ R) t
  middle_neg : ∀ t ∈ Ioo peak (1-peak), deriv (coreZ R) t < 0
  top_pos : ∀ t ∈ Ioc (1-peak) 1, 0 < deriv (coreZ R) t

theorem exists_profile (bound : ℝ) : ∃ R > bound, 0 < R ∧ Nonempty (Profile R) := by
  obtain ⟨R,q,hb,hR,hq,hc,hc',h₀,h₁⟩ := exists_radius_criticalPoint bound
  have hi : q ∈ Ioo 0 1 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have hz : deriv (coreZ R) q = 0 := by rw [deriv_coreZ R (Ioo_subset_Icc_self hi),hc,mul_zero]
  have hd : deriv (deriv (coreZ R)) q < 0 := by
    rw [secondDeriv_coreZ_critical hi hc]
    exact mul_neg_of_pos_of_neg (multiplier_pos R (Ioo_subset_Icc_self hi)) (mul_neg_of_pos_of_neg hR hc')
  refine ⟨R,hb,hR,⟨⟨q,hq,hz,(deriv_coreZ_reflect R hi).trans hz,hd,
    (secondDeriv_coreZ_reflect R hi).symm ▸ neg_pos.mpr hd,?_,?_,?_⟩⟩⟩
  · intro t ht
    have ht' : t ∈ Icc 0 1 := ⟨ht.1,ht.2.le.trans hi.2.le⟩
    rw [deriv_coreZ R ht']
    exact mul_pos (multiplier_pos R ht') (h₀ t ht)
  · intro t ht
    have ht' : t ∈ Icc 0 1 := ⟨(hi.1.trans ht.1).le,by linarith [ht.2,hi.1]⟩
    rw [deriv_coreZ R ht']
    apply mul_neg_of_pos_of_neg (multiplier_pos R ht')
    rcases le_or_gt t (1/2) with h|h
    · exact h₁ _ ⟨ht.1,h⟩
    · rw [← slopeFactor_reflect]
      exact h₁ _ ⟨by linarith [ht.2],by linarith⟩
  · intro t ht
    have ht' : t ∈ Icc 0 1 := ⟨by linarith [ht.1, hi.2],ht.2⟩
    rw [deriv_coreZ R ht']
    apply mul_pos (multiplier_pos R ht')
    rw [← slopeFactor_reflect]
    exact h₀ _ ⟨by linarith [ht.2],by linarith [ht.1]⟩

namespace Profile

variable {R : ℝ} (P : Profile R)

theorem bottom_strictMonoOn : StrictMonoOn (coreZ R) (Icc 0 P.peak) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (smooth_coreZ R).continuous.continuousOn
  rw [interior_Icc]
  exact fun z hz ↦ P.bottom_pos z ⟨hz.1.le,hz.2⟩

theorem middle_strictAntiOn : StrictAntiOn (coreZ R) (Icc P.peak (1-P.peak)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (smooth_coreZ R).continuous.continuousOn
  rw [interior_Icc]
  exact P.middle_neg

theorem top_strictMonoOn : StrictMonoOn (coreZ R) (Icc (1-P.peak) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (smooth_coreZ R).continuous.continuousOn
  rw [interior_Icc]
  exact fun z hz ↦ P.top_pos z ⟨hz.1,hz.2.le⟩

theorem exists_crossing_parameter : ∃ c ∈ Ioo (1/4) P.peak, coreZ R c = 1/2 := by
  have hp := P.peak_mem
  have hq : coreZ R (1/4) = 1/4 := coreZ_collar R (by constructor <;> norm_num) (.inl le_rfl)
  have hhalf := P.middle_strictAntiOn (show P.peak ∈ Icc P.peak (1-P.peak) from ⟨le_rfl,by linarith [hp.2]⟩)
    (show 1/2 ∈ Icc P.peak (1-P.peak) from ⟨hp.2.le,by linarith [hp.2]⟩) hp.2
  rw [coreZ_half] at hhalf
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hp.1.le (smooth_coreZ R).continuous.continuousOn
    (show 1/2 ∈ Icc (coreZ R (1/4)) (coreZ R P.peak) from ⟨by rw [hq]; norm_num,hhalf.le⟩)
  exact ⟨c,⟨hc.1.lt_of_ne (by rintro rfl; linarith),hc.2.lt_of_ne (by rintro rfl; linarith)⟩,he⟩

end Profile

end

end Turaev94.RibbonGraphs.Curl
