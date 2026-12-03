/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Twist
public import Turaev94.RibbonGraphs.Composition

/-!
# Unwinding a pair of opposite twists in the slab

The total angle rises from zero to an integral number of turns in the lower half and
falls back to zero in the upper half. Scaling this angle gives a smooth ambient isotopy
relative to both boundary planes. Its terminal map carries the straight parametrized
band onto the two compressed helical bands, with the original width coordinate.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Twist

open Set
open scoped ContDiff

noncomputable section

/-- Rotation about the vertical line through the center of the first boundary interval. -/
def rotate (θ : ℝ) (p : Space) : Space :=
  (1 + (p.1-1)*Real.cos θ - p.2.1*Real.sin θ,
   (p.1-1)*Real.sin θ + p.2.1*Real.cos θ, p.2.2)

theorem rotate_zero (p : Space) : rotate 0 p = p := by
  rcases p with ⟨x,y,z⟩
  simp [rotate]

theorem rotate_rotate (θ φ : ℝ) (p : Space) : rotate θ (rotate φ p) = rotate (θ+φ) p := by
  rcases p with ⟨x,y,z⟩
  simp only [rotate, Real.cos_add, Real.sin_add, Prod.mk.injEq, and_true]
  constructor <;> ring

/-- A smooth rotation profile which is zero on the boundary planes gives a relative isotopy. -/
def rotationIsotopy (θ : ℝ → ℝ) (hs : ContDiff ℝ ∞ θ) (h₀ : θ 0 = 0) (h₁ : θ 1 = 0) :
    AmbientIsotopy where
  forward q := rotate (q.1 * θ q.2.2.2) q.2
  backward q := rotate (-(q.1 * θ q.2.2.2)) q.2
  smooth := by unfold rotate; fun_prop
  smooth_inv := by unfold rotate; fun_prop
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv t _ p _ := by
    change rotate (-(t*θ p.2.2)) (rotate (t*θ p.2.2) p) = _
    rw [rotate_rotate, neg_add_cancel, rotate_zero]
  right_inv t _ p _ := by
    change rotate (t*θ p.2.2) (rotate (-(t*θ p.2.2)) p) = _
    rw [rotate_rotate, add_neg_cancel, rotate_zero]
  start p _ := by rw [zero_mul, rotate_zero]
  fixed t _ p hp := by
    obtain h | h := hp <;> rw [h] <;> first | rw [h₀, mul_zero, rotate_zero] | rw [h₁, mul_zero, rotate_zero]

theorem rotationIsotopy_endpoint (θ : ℝ → ℝ) (hs : ContDiff ℝ ∞ θ) (h₀ h₁) (p : Space) :
    (rotationIsotopy θ hs h₀ h₁).endpoint p = rotate (θ p.2.2) p := by
  change rotate (1 * θ p.2.2) p = _
  rw [one_mul]

/-- The real-valued angle of the lower twist followed by the opposite upper twist. -/
def cancellingAngle (n : ℤ) (z : ℝ) := angle n (2*z) + angle (-n) (2*z-1)

theorem smooth_cancellingAngle (n : ℤ) : ContDiff ℝ ∞ (cancellingAngle n) :=
  ((smooth_angle n).comp (contDiff_const.mul contDiff_id)).add
    ((smooth_angle (-n)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem cancellingAngle_lower (n : ℤ) {z : ℝ} (h : z ≤ 1/2) :
    cancellingAngle n z = angle n (2*z) := by
  unfold cancellingAngle angle
  rw [ crossingTime_bottom (show 2*z-1 ≤ 1/4 by linarith), mul_zero, add_zero]

theorem cancellingAngle_upper (n : ℤ) {z : ℝ} (h : 1/2 ≤ z) :
    cancellingAngle n z = angle (-n) (2*z-1) + n*(2*Real.pi) := by
  unfold cancellingAngle angle
  rw [ crossingTime_top (show 3/4 ≤ 2*z by linarith), mul_one, add_comm]

/-- Explicit relative ambient isotopy for the two signs of the twist inverse relation. -/
def cancellationIsotopy (n : ℤ) : AmbientIsotopy :=
  rotationIsotopy (cancellingAngle n) (smooth_cancellingAngle n)
    (by rw [cancellingAngle_lower n (by norm_num), mul_zero, angle, crossingTime_bottom (by norm_num),
            mul_zero])
    (by rw [cancellingAngle_upper n (by norm_num), angle, crossingTime_top (by norm_num)]
        push_cast
        ring)

theorem cancellationIsotopy_lower (n : ℤ) (s z : ℝ) (hz : z ≤ 1) :
    (cancellationIsotopy n).endpoint (rectangleParam (0 : Fin 1) (s,z/2)) =
      compressHeight 0 (param n (s,z)) := by
  rw [cancellationIsotopy, rotationIsotopy_endpoint, rectangleParam_apply]
  rw [show cancellingAngle n (z/2) = angle n z by
    rw [cancellingAngle_lower n (by linarith), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
  simp only [rotate, compressHeight, param, radius, cosine, sine, Fin.val_zero, Nat.cast_zero,
    zero_add, zero_mul, sub_zero]
  congr 2 <;> ring

theorem cancellationIsotopy_upper (n : ℤ) (s z : ℝ) (hz : 0 ≤ z) :
    (cancellationIsotopy n).endpoint (rectangleParam (0 : Fin 1) (s,1/2+z/2)) =
      compressHeight (1/2) (param (-n) (s,z)) := by
  rw [cancellationIsotopy, rotationIsotopy_endpoint, rectangleParam_apply]
  rw [show cancellingAngle n (1/2 + z/2) = angle (-n) z + n*(2*Real.pi) by
    rw [cancellingAngle_upper n (by linarith), show 2*(1/2 + z/2)-1 = z by ring]]
  simp only [rotate, compressHeight, param, radius, cosine, sine, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi, Fin.val_zero, Nat.cast_zero, zero_add, zero_mul, sub_zero]
  congr 2 <;> ring

/-- The terminal diffeomorphism takes the entire straight ribbon to the geometric stack. -/
theorem cancellationIsotopy_image (n : ℤ) (dir : Base) :
    (cancellationIsotopy n).endpoint '' (verticalBand (0 : Fin 1) dir).support =
      stackedSupport (surface n dir) (surface (-n) dir) := by
  change _ = compressHeight 0 '' (pieces n dir).support ∪ compressHeight (1/2) '' (pieces (-n) dir).support
  rw [pieces_support, pieces_support]
  ext x
  constructor
  · rintro ⟨_, ⟨⟨s,z⟩, ⟨hs,hz⟩, rfl⟩, rfl⟩
    by_cases h : z ≤ 1/2
    · left
      refine ⟨_, ⟨(s, 2*z), ⟨hs, ⟨by linarith [hz.1], by linarith⟩⟩, rfl⟩, ?_⟩
      have he := (cancellationIsotopy_lower n s (2*z) (by linarith)).symm
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
      exact he
    · right
      refine ⟨_, ⟨(s, 2*z-1), ⟨hs, ⟨by linarith, by linarith [hz.2]⟩⟩, rfl⟩, ?_⟩
      have he := (cancellationIsotopy_upper n s (2*z-1) (by linarith)).symm
      rw [show 1/2+(2*z-1)/2 = z by ring] at he
      exact he
  · rintro (⟨_, ⟨⟨s,z⟩, ⟨hs,hz⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨s,z⟩, ⟨hs,hz⟩, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨(s,z/2), ⟨hs, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩, rfl⟩,
        cancellationIsotopy_lower n s z hz.2⟩
    · exact ⟨_, ⟨(s,1/2+z/2), ⟨hs, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩, rfl⟩,
        cancellationIsotopy_upper n s z hz.1⟩

end

end Turaev94.RibbonGraphs.Twist
