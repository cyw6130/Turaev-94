/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlMotion

/-!
# Blackboard framing of the displaced helicoid

The picture Jacobian is a positive factor times the sum of the original cosine
and a term proportional to the radius and angular speed. Where the cosine is
nonpositive the speed has a strictly positive lower bound on a compact set.
This gives one radius for the whole closed band.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl

open Set
open scoped ContDiff

noncomputable section

private theorem transition_deriv_pos {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < deriv Real.smoothTransition x := by
  have glue (u : ℝ) : HasDerivAt expNegInvGlue (u⁻¹^2 * expNegInvGlue u) u := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u
  have hr := (glue (1-x)).comp x ((hasDerivAt_id x).const_sub 1)
  have h := (glue x).div ((glue x).add hr) (Real.smoothTransition.pos_denom x).ne'
  rw [show deriv Real.smoothTransition x = _ from h.deriv]
  have hx' := expNegInvGlue.pos_of_pos hx.1
  have hy' := expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2)
  apply div_pos _ (sq_pos_of_pos (Real.smoothTransition.pos_denom _))
  dsimp
  nlinarith only [mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr hx.1)) hx') hy',
    mul_pos hx' (mul_pos (sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hx.2))) hy')]

theorem crossingTime_deriv_pos {z : ℝ} (hz : z ∈ Ioo (1/4) (3/4)) :
    0 < deriv crossingTime z := by
  have h := (Real.smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by decide)
    (2*z-1/2)).hasDerivAt.comp z (((hasDerivAt_id z).const_mul 2).sub_const (1/2))
  change 0 < deriv (Real.smoothTransition ∘ fun x ↦ 2*x-1/2) z
  erw [h.deriv]
  exact mul_pos (transition_deriv_pos ⟨by linarith [hz.1],by linarith [hz.2]⟩) (by norm_num)

def radialSpeed (n : ℤ) (z : ℝ) := z*(1-z)*(n:ℝ)*deriv (Twist.angle n) z

theorem angle_deriv (n : ℤ) (z : ℝ) :
    deriv (Twist.angle n) z = (n:ℝ)*(2*Real.pi)*deriv crossingTime z :=
  ((contDiff_crossingTime.differentiable (by decide) z).hasDerivAt.const_mul _).deriv

private theorem speed_nonneg (n : ℤ) {z : ℝ} (hz : z ∈ Icc 0 1) : 0 ≤ radialSpeed n z := by
  have hm : Monotone crossingTime := fun x y h ↦ Real.smoothTransition.monotone
    (show 2*x-1/2 ≤ 2*y-1/2 by linarith)
  rw [radialSpeed, angle_deriv]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))
    (sq_nonneg (n:ℝ))) Real.pi_pos.le) (hm.deriv_nonneg (x := z))]

private theorem speed_pos_of_cosine_nonpos (n : ℤ) {z : ℝ} (h : Twist.cosine n z ≤ 0) :
    0 < radialSpeed n z := by
  have hi : z ∈ Ioo (1/4) (3/4) := by
    by_contra hn
    have hc := (Twist.boundary_angle n (z := z) (by simpa only [mem_Ioo,not_and_or,not_lt] using hn)).1
    linarith
  have hn : (n:ℝ) ≠ 0 := by
    intro e
    norm_num [Twist.cosine,Twist.angle,e] at h
  rw [radialSpeed, angle_deriv]
  nlinarith only [mul_pos (mul_pos (mul_pos (mul_pos (show 0 < z by linarith [hi.1])
    (show 0 < 1-z by linarith [hi.2])) (sq_pos_of_ne_zero hn)) Real.pi_pos) (crossingTime_deriv_pos hi)]

/-- A radius for which every transverse interval has positive picture Jacobian. -/
theorem exists_radius (n : ℤ) : ∃ R : ℝ, ∀ p ∈ unitSquare,
    0 < Twist.cosine n p.2 + (R+Twist.radius p)*radialSpeed n p.2 := by
  have hc : IsCompact (Icc (0:ℝ) 1 ∩ {z | Twist.cosine n z ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le (Twist.smooth_cosine n).continuous continuous_const)
  have hs : Continuous (radialSpeed n) := by
    have h := (Twist.smooth_angle n).continuous_deriv (by simp)
    unfold radialSpeed
    fun_prop
  obtain ⟨δ,hδ,lower⟩ := hc.exists_forall_le' hs.continuousOn
    (fun z hz ↦ speed_pos_of_cosine_nonpos n hz.2)
  refine ⟨2 + 1/δ, fun p hp ↦ ?_⟩
  have hr : 1 ≤ 2+1/δ+Twist.radius p := by
    unfold Twist.radius
    linarith [hp.1.1, one_div_pos.mpr hδ]
  rcases lt_or_ge 0 (Twist.cosine n p.2) with h|h
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (zero_le_one.trans hr) (speed_nonneg n hp.2))
  · have hb := lower p.2 ⟨hp.2,h⟩
    have hw : 1/δ < 2+1/δ+Twist.radius p := by unfold Twist.radius; linarith [hp.1.1]
    have hd := mul_lt_mul_of_pos_right hw hδ
    rw [one_div_mul_cancel hδ.ne'] at hd
    have hcos : -1 ≤ Twist.cosine n p.2 := Real.neg_one_le_cos _
    linarith [mul_le_mul_of_nonneg_left hb (zero_le_one.trans hr)]

theorem exists_radius_bound (n : ℤ) : ∃ b : ℝ, ∀ R ≥ b, ∀ p ∈ unitSquare,
    0 < Twist.cosine n p.2 + (R+Twist.radius p)*radialSpeed n p.2 := by
  obtain ⟨b,hb⟩ := exists_radius n
  exact ⟨b,fun R h p hp ↦ (hb p hp).trans_le (by
    gcongr
    exact speed_nonneg n hp.2)⟩

/-- The signed area in the picture plane of the actual endpoint chart. -/
theorem pictureArea_param (n : ℤ) (R : ℝ) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    let k := (n:ℝ)*((R+Twist.radius p)*Twist.sine n p.2)
    pictureArea (picture (fderiv ℝ (param n R) p (1,0)))
        (picture (fderiv ℝ (param n R) p (0,1))) =
      Real.exp k / (Real.exp k*p.2+(1-p.2))^2 / 5 *
        (Twist.cosine n p.2+(R+Twist.radius p)*radialSpeed n p.2) := by
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  let θ := Twist.angle n
  let c := Twist.cosine n p.2
  let s := Twist.sine n p.2
  let speed := deriv θ p.2
  let r := R+Twist.radius p
  let dr := (1/5:ℝ) • dx
  have hr : HasFDerivAt (fun q ↦ R+Twist.radius q) dr p :=
    (((dx.hasFDerivAt.const_mul (1/5:ℝ)).const_add (-1/10:ℝ)).const_add R)
  have ha := (Twist.smooth_angle n).differentiable (by decide) p.2
  have hc : HasFDerivAt (fun q : ℝ × ℝ ↦ Twist.cosine n q.2) ((-s*speed) • dz) p :=
    ha.hasDerivAt.cos.comp_hasFDerivAt p dz.hasFDerivAt
  have hs : HasFDerivAt (fun q : ℝ × ℝ ↦ Twist.sine n q.2) ((c*speed) • dz) p :=
    ha.hasDerivAt.sin.comp_hasFDerivAt p dz.hasFDerivAt
  have hx := (hr.mul hc).const_add (1-R)
  have hy := hr.mul hs
  have hz := HeightShift.hasFDerivAt_height (hy.const_mul (n:ℝ)) dz.hasFDerivAt hp.2
  rw [show fderiv ℝ (param n R) p = _ from (hx.prodMk (hy.prodMk hz)).fderiv]
  dsimp [pictureArea,picture,dx,dz,dr,radialSpeed,θ,c,s,speed,r]
  simp only [add_apply, smul_apply, smul_eq_mul,
    show (ContinuousLinearMap.fst ℝ ℝ ℝ) (1,0) = 1 from rfl,
    show (ContinuousLinearMap.fst ℝ ℝ ℝ) (0,1) = 0 from rfl,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) (1,0) = 0 from rfl,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1) = 1 from rfl]
  have h := Twist.square_sum n p.2
  linear_combination (norm := ring_nf) (Real.exp ((n:ℝ)*((R+Twist.radius p)*Twist.sine n p.2)) /
    (Real.exp ((n:ℝ)*((R+Twist.radius p)*Twist.sine n p.2))*p.2+(1-p.2))^2 / 5 *
    ((R+Twist.radius p)*p.2*(1-p.2)*(n:ℝ)*deriv (Twist.angle n) p.2)) * h

end

end Turaev94.RibbonGraphs.Curl
