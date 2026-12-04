/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation
public import Turaev94.RibbonGraphs.RealizationProofs.TwistCancellation
public import Turaev94.RibbonGraphs.Coupon
import Mathlib.Tactic.Linarith

/-!
# The geometric coupon belt move of Figure I.3.2

Rotate the entire coupon rigidly about a vertical axis. Below the coupon the
angle goes from zero to an integral number of turns. Above the coupon it
returns to zero. At the terminal time the coupon is pointwise fixed and the
two incident bundles have opposite full twists, for arbitrary arities.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponBelt

open CategoryTheory Set Twist ElementaryCoupon
open scoped ContDiff

noncomputable section

/-- Rotation angle for a belt with `n` lower turns and `-n` upper turns. -/
def beltAngle (n : ℤ) (z : ℝ) := angle n (3*z) + angle (-n) (3*z-2)

theorem contDiff_beltAngle (n : ℤ) : ContDiff ℝ ∞ (beltAngle n) :=
  ((smooth_angle n).comp (contDiff_const.mul contDiff_id)).add
    ((smooth_angle (-n)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem beltAngle_lower (n : ℤ) {z : ℝ} (hz : z ≤ 1/3) :
    beltAngle n z = angle n (3*z) := by
  simp only [beltAngle,angle,crossingTime_bottom (show 3*z-2 ≤ 1/4 by linarith),
    mul_zero,add_zero]

theorem beltAngle_upper (n : ℤ) {z : ℝ} (hz : 2/3 ≤ z) :
    beltAngle n z = angle (-n) (3*z-2) + n*(2*Real.pi) := by
  unfold beltAngle
  rw [angle,crossingTime_top (show 3/4 ≤ 3*z by linarith),mul_one,add_comm]

theorem beltAngle_coupon (n : ℤ) {z : ℝ} (hz : z ∈ Icc (1/3 : ℝ) (2/3)) :
    beltAngle n z = n*(2*Real.pi) := by
  unfold beltAngle angle
  rw [crossingTime_bottom (show 3*z-2 ≤ 1/4 by linarith [hz.2]),
    crossingTime_top (show 3/4 ≤ 3*z by linarith [hz.1])]
  ring

theorem beltAngle_collar (n : ℤ) {z : ℝ} (hz : z ≤ 1/12 ∨ 1-1/12 ≤ z) :
    beltAngle n z = 0 := by
  obtain hl | hu := hz
  · rw [beltAngle_lower n (by linarith),angle,crossingTime_bottom (by linarith),mul_zero]
  · rw [beltAngle_upper n (by linarith),angle,crossingTime_top (by linarith)]
    push_cast
    ring

/-- The time-dependent rotations fix both boundary planes throughout the motion. -/
def isotopy (n : ℤ) : AmbientIsotopy :=
  rotationIsotopy (beltAngle n) (contDiff_beltAngle n)
    (beltAngle_collar n (.inl (by norm_num))) (beltAngle_collar n (.inr (by norm_num)))

theorem atTime_collared (n : ℤ) (τ : ℝ) (hτ : τ ∈ Icc 0 1) :
    ((isotopy n).atTime τ hτ).Collared := by
  refine ⟨1/12,by norm_num,fun p hp ↦ ?_⟩
  rw [AmbientIsotopy.atTime_endpoint]
  change rotate (τ * beltAngle n p.2.2) p = _
  rw [beltAngle_collar n (hp.imp LT.lt.le LT.lt.le),mul_zero,rotate_zero]

theorem collared (n : ℤ) : (isotopy n).Collared := by
  refine ⟨1/12,by norm_num,fun p hp ↦ ?_⟩
  rw [isotopy,rotationIsotopy_endpoint,beltAngle_collar n (hp.imp LT.lt.le LT.lt.le),rotate_zero]

theorem rotate_add_turns (θ : ℝ) (n : ℤ) (p : Space) :
    rotate (θ + n*(2*Real.pi)) p = rotate θ p := by
  simp only [rotate,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

/-- Rigid motion on the full coupon, including all attachment intervals. -/
theorem coupon_motion (n : ℤ) (τ : ℝ) {p : Space} (hz : p.2.2 ∈ Icc (1/3 : ℝ) (2/3)) :
    (isotopy n).forward (τ,p) = rotate (τ*(n*(2*Real.pi))) p := by
  change rotate (τ * beltAngle n p.2.2) p = _
  rw [beltAngle_coupon n hz]

theorem endpoint_coupon (n : ℤ) {p : Space} (hz : p.2.2 ∈ Icc (1/3 : ℝ) (2/3)) :
    (isotopy n).endpoint p = p := by
  rw [isotopy,rotationIsotopy_endpoint,beltAngle_coupon n hz]
  simpa only [zero_add,rotate_zero] using rotate_add_turns 0 n p

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t)

/-- The colored coupon and the two helically wound bundles at the end of the belt move. -/
def surface (n : ℤ) : ColoredRibbonSurface C s t :=
  (isotopy n).mapColoredSurface (coloredSurface s t f) (collared n)

theorem lower_band_chart (n : ℤ) (i : Fin s.length) (u z : ℝ) (hz : z ∈ Icc 0 1) :
    ((surface f n).surface.band (finSumFinEquiv (.inl i : Fin s.length ⊕ Fin t.length))).param
      (u,z) = rotate (angle n z) ((bandBox i .bottom).point (u,z)) := by
  change (isotopy n).endpoint ((boxes (finSumFinEquiv.symm (finSumFinEquiv
    (.inl i : Fin s.length ⊕ Fin t.length)))).point _) = _
  rw [Equiv.symm_apply_apply]
  change (isotopy n).endpoint ((bandBox i .bottom).point (u,z)) = _
  rw [isotopy,rotationIsotopy_endpoint]
  congr 2
  have he : ((bandBox i .bottom).point (u,z)).2.2 = z/3 := by rw [FlatBox.point_apply]; dsimp [bandBox]; ring
  rw [he,beltAngle_lower n (by linarith [hz.2])]
  congr 1
  ring

theorem upper_band_chart (n : ℤ) (j : Fin t.length) (u z : ℝ) (hz : z ∈ Icc 0 1) :
    ((surface f n).surface.band (finSumFinEquiv (.inr j : Fin s.length ⊕ Fin t.length))).param
      (u,z) = rotate (angle (-n) z) ((bandBox j .top).point (u,z)) := by
  change (isotopy n).endpoint ((boxes (finSumFinEquiv.symm (finSumFinEquiv
    (.inr j : Fin s.length ⊕ Fin t.length)))).point _) = _
  rw [Equiv.symm_apply_apply]
  change (isotopy n).endpoint ((bandBox j .top).point (u,z)) = _
  rw [isotopy,rotationIsotopy_endpoint]
  have he : ((bandBox j .top).point (u,z)).2.2 = 2/3+z/3 := by
    rw [FlatBox.point_apply]; dsimp [bandBox]; ring
  rw [he,beltAngle_upper n (by linarith [hz.1]),rotate_add_turns,show 3*(2/3+z/3)-2=z by ring]

theorem coupon_chart (n : ℤ) (q : Fin 1) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    ((surface f n).surface.coupon q).param p = ((coloredSurface s t f).surface.coupon q).param p :=
  endpoint_coupon n (((mem_couponBox s.length t.length _).mp ⟨p,hp,rfl⟩).2.2)

/-- One negative lower turn and one positive upper turn cancel on a labeled coupon. -/
theorem belt_isotopyClass_eq :
    (surface f (-1)).isotopyClass = (coloredSurface s t f).isotopyClass :=
  ((isotopy (-1)).ambientIsotopic_mapColoredSurface _ (collared (-1))).isotopyClass_eq.symm

end

end Turaev94.RibbonGraphs.CouponBelt
