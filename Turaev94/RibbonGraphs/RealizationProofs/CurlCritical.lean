/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlFraming
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The critical levels of the projected single curl

The derivative of the core height has the sign of one plus the radius times
`slopeFactor`. On the lower half of the band this factor crosses zero transversely
at a quarter turn. For all sufficiently large radii the core has one nondegenerate
maximum there. Reflection gives the minimum above the middle parameter.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl

open Set Filter
open scoped ContDiff Topology

noncomputable section

theorem crossingTime_monotone : Monotone crossingTime :=
  fun x y h ↦ Real.smoothTransition.monotone (show 2*x - 1/2 ≤ 2*y - 1/2 by linarith)

theorem crossingTime_strictMonoOn : StrictMonoOn crossingTime (Icc (1/4) (3/4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) contDiff_crossingTime.continuous.continuousOn
  rw [interior_Icc]
  exact fun _ h ↦ crossingTime_deriv_pos h

theorem angle_one_half : Twist.angle 1 (1/2) = Real.pi := by
  have h : crossingTime (1/2) = 1/2 := by
    norm_num [crossingTime,Real.smoothTransition]
    field_simp
    norm_num
  rw [Twist.angle,h]
  push_cast
  ring

theorem angle_one_monotone : Monotone (Twist.angle 1) := by
  intro x y h
  unfold Twist.angle
  exact mul_le_mul_of_nonneg_left (crossingTime_monotone h) (by positivity)

theorem angle_one_strictMonoOn : StrictMonoOn (Twist.angle 1) (Icc (1/4) (3/4)) := by
  intro x hx y hy h
  unfold Twist.angle
  exact mul_lt_mul_of_pos_left (crossingTime_strictMonoOn hx hy h) (by positivity)

theorem angle_one_deriv_pos {t : ℝ} (ht : t ∈ Ioo (1/4) (3/4)) : 0 < deriv (Twist.angle 1) t := by
  rw [angle_deriv]
  exact mul_pos (by positivity) (crossingTime_deriv_pos ht)

theorem crossingTime_reflect (t : ℝ) : crossingTime (1-t) = 1-crossingTime t := by
  let x := 2*t-1/2
  change Real.smoothTransition (2*(1-t)-1/2) = 1-Real.smoothTransition x
  rw [show 2*(1-t)-1/2 = 1-x by dsimp [x]; ring]
  simp only [Real.smoothTransition,sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1-x))]
  field_simp [(Real.smoothTransition.pos_denom x).ne']
  ring

theorem angle_one_reflect (t : ℝ) : Twist.angle 1 (1-t) = 2*Real.pi-Twist.angle 1 t := by
  simp only [Twist.angle,crossingTime_reflect,Int.cast_one,one_mul]
  ring

theorem cosine_one_reflect (t : ℝ) : Twist.cosine 1 (1-t) = Twist.cosine 1 t := by
  simp [Twist.cosine,angle_one_reflect,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]

theorem sine_one_reflect (t : ℝ) : Twist.sine 1 (1-t) = -Twist.sine 1 t := by
  simp [Twist.sine,angle_one_reflect,Real.sin_sub,Real.cos_two_pi,Real.sin_two_pi]

theorem hasDerivAt_sine_one (t : ℝ) : HasDerivAt (Twist.sine 1)
    (Twist.cosine 1 t * deriv (Twist.angle 1) t) t :=
  ((Twist.smooth_angle 1).differentiable (by decide) t).hasDerivAt.sin

theorem hasDerivAt_cosine_one (t : ℝ) : HasDerivAt (Twist.cosine 1)
    (-Twist.sine 1 t * deriv (Twist.angle 1) t) t :=
  ((Twist.smooth_angle 1).differentiable (by decide) t).hasDerivAt.cos

/-- Contribution of the circular displacement to the sign of the height derivative. -/
def slopeFactor (t : ℝ) := t*(1-t)*deriv (Twist.sine 1) t

theorem smooth_slopeFactor : ContDiff ℝ ∞ slopeFactor := by
  have hd : ContDiff ℝ ∞ (deriv (Twist.sine 1)) := (contDiff_infty_iff_deriv.mp (Twist.smooth_sine 1)).2
  exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul hd

theorem slopeFactor_eq (t : ℝ) :
    slopeFactor t = (t*(1-t)*deriv (Twist.angle 1) t)*Twist.cosine 1 t := by
  rw [slopeFactor,(hasDerivAt_sine_one t).deriv]
  ring

private theorem slopeFactor_deriv_quarter {t : ℝ} (h : Twist.angle 1 t = Real.pi/2) :
    deriv slopeFactor t = -(t*(1-t)*(deriv (Twist.angle 1) t)^2) := by
  let f (x : ℝ) := x*(1-x)*deriv (Twist.angle 1) x
  have hf : ContDiff ℝ ∞ f := (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
    (contDiff_infty_iff_deriv.mp (Twist.smooth_angle 1)).2
  rw [show slopeFactor = f * Twist.cosine 1 from funext slopeFactor_eq, ((hf.differentiable (by decide) t).hasDerivAt.mul (hasDerivAt_cosine_one t)).deriv]
  simp [f,Twist.sine,Twist.cosine,h]
  ring

private theorem exists_quarter : ∃ q ∈ Ioo (1/4 : ℝ) (1/2), Twist.angle 1 q = Real.pi/2 := by
  have h₀ : Twist.angle 1 (1/4) = 0 := by rw [Twist.angle,crossingTime_bottom le_rfl,mul_zero]
  obtain ⟨q,hq,h⟩ := intermediate_value_Icc (f := Twist.angle 1) (by norm_num : (1/4:ℝ) ≤ 1/2)
    (Twist.smooth_angle 1).continuous.continuousOn (show Real.pi/2 ∈ Icc _ _ by
      rw [h₀,angle_one_half]; constructor <;> linarith [Real.pi_pos])
  refine ⟨q,⟨hq.1.lt_of_ne ?_,hq.2.lt_of_ne ?_⟩,h⟩
  · rintro rfl
    linarith [Real.pi_pos]
  · rintro rfl
    linarith [angle_one_half, Real.pi_pos]

/-- On the first half, the height derivative changes sign once, and its zero is simple.
The radius can exceed an arbitrary preceding bound for the blackboard framing. -/
theorem exists_radius_criticalPoint (bound : ℝ) :
    ∃ (R q : ℝ), bound < R ∧ 0 < R ∧ q ∈ Ioo (1/4) (1/2) ∧
      1+R*slopeFactor q = 0 ∧ deriv slopeFactor q < 0 ∧
      (∀ z ∈ Ico 0 q, 0 < 1+R*slopeFactor z) ∧
      ∀ z ∈ Ioc q (1/2), 1+R*slopeFactor z < 0 := by
  obtain ⟨a,ha,ht⟩ := exists_quarter
  have hfa : slopeFactor a = 0 := by rw [slopeFactor_eq,Twist.cosine,ht,Real.cos_pi_div_two,mul_zero]
  have hd : deriv slopeFactor a < 0 := by
    rw [slopeFactor_deriv_quarter ht]
    have hp := angle_one_deriv_pos (show a ∈ Ioo (1/4) (3/4) from ⟨ha.1,by linarith [ha.2]⟩)
    exact neg_neg_of_pos (mul_pos (mul_pos (by linarith [ha.1]) (by linarith [ha.2])) (sq_pos_of_pos hp))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((smooth_slopeFactor.continuous_deriv (by simp)).continuousAt.eventually_lt continuousAt_const hd)
  let b := a + min ε (1/2-a)/2
  have hpos := lt_min hε (sub_pos.mpr ha.2)
  have hab : a < b := by dsimp [b]; linarith
  have hb : b < 1/2 := by dsimp [b]; linarith [min_le_right ε (1/2-a)]
  have hbε : b < a+ε := by dsimp [b]; linarith [min_le_left ε (1/2-a)]
  have negDeriv (z : ℝ) (hz : z ∈ Icc a b) : deriv slopeFactor z < 0 := by
    apply he
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
    linarith [hz.2]
  have anti : StrictAntiOn slopeFactor (Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc ..) smooth_slopeFactor.continuous.continuousOn
      (fun z hz ↦ negDeriv z (interior_subset hz))
  have hneg (z : ℝ) (hz : z ∈ Icc b (1/2)) : 0 < -slopeFactor z := by
    have hiz : z ∈ Icc (1/4:ℝ) (3/4) := ⟨by linarith [hz.1,ha.1],by linarith [hz.2]⟩
    have hθ : Real.pi/2 < Twist.angle 1 z := ht ▸ angle_one_strictMonoOn
      (show a ∈ Icc (1/4:ℝ) (3/4) from ⟨ha.1.le,by linarith [ha.2]⟩) hiz (hab.trans_le hz.1)
    have hπ := (angle_one_monotone hz.2).trans_eq angle_one_half
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hπ hθ
    rw [Real.cos_pi_div_two] at hc
    rw [slopeFactor_eq]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by linarith [hiz.1]) (by linarith [hiz.2]))
      (angle_one_deriv_pos ⟨by linarith [hz.1,ha.1],by linarith [hz.2]⟩)) hc)
  obtain ⟨m,hm,hsmall⟩ := isCompact_Icc.exists_forall_le' smooth_slopeFactor.continuous.neg.continuousOn hneg
  let R := max bound (1/m) + 1
  have hR : 1/m < R := (le_max_right ..).trans_lt (lt_add_one _)
  have hR₀ := (one_div_pos.mpr hm).trans hR
  have far (z : ℝ) (hz : z ∈ Icc b (1/2)) : 1+R*slopeFactor z < 0 := by
    have h₁ := (div_lt_iff₀ hm).mp hR
    have h₂ := mul_le_mul_of_nonneg_left (hsmall z hz) hR₀.le
    dsimp at h₂
    linarith
  have near (z : ℝ) (hz : z ∈ Icc 0 a) : 0 < 1+R*slopeFactor z := by
    have h₀ : 0 ≤ Twist.angle 1 z := by
      unfold Twist.angle
      exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
    have hc := Real.cos_nonneg_of_mem_Icc (show Twist.angle 1 z ∈ Icc (-(Real.pi/2)) (Real.pi/2)
      from ⟨by linarith [Real.pi_pos],(angle_one_monotone hz.2).trans_eq ht⟩)
    rw [slopeFactor_eq]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hR₀.le (mul_nonneg (mul_nonneg
      (mul_nonneg hz.1 (by linarith [hz.2,ha.2])) angle_one_monotone.deriv_nonneg) hc))
  have fcont : Continuous (fun z ↦ 1+R*slopeFactor z) := continuous_const.add
    (continuous_const.mul smooth_slopeFactor.continuous)
  obtain ⟨q,hq,hfq⟩ := intermediate_value_Icc' hab.le fcont.continuousOn
    (show (0:ℝ) ∈ Icc (1+R*slopeFactor b) (1+R*slopeFactor a) from
      ⟨(far _ ⟨le_rfl,hb.le⟩).le,by rw [hfa]; norm_num⟩)
  change 1+R*slopeFactor q = 0 at hfq
  refine ⟨R,q,(le_max_left ..).trans_lt (lt_add_one _),hR₀,⟨ha.1.trans_le hq.1,hq.2.trans_lt hb⟩,
    hfq,negDeriv q hq,?_,?_⟩
  · intro z hz
    rcases le_or_gt z a with h|h
    · exact near _ ⟨hz.1,h⟩
    · linarith [mul_lt_mul_of_pos_left (anti ⟨h.le,hz.2.le.trans hq.2⟩ hq hz.2) hR₀]
  · intro z hz
    rcases le_or_gt b z with h|h
    · exact far _ ⟨h,hz.2⟩
    · linarith [mul_lt_mul_of_pos_left (anti hq ⟨hq.1.trans hz.1.le,h.le⟩ hz.1) hR₀]

end

end Turaev94.RibbonGraphs.Curl
