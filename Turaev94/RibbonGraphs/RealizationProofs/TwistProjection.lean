/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Twist
public import Turaev94.RibbonGraphs.Projection
import Mathlib.Topology.Order.IntermediateValue

/-!
# Projection of the helicoidal twist chart

The signed Jacobian of the standard picture projection is one fifth of the cosine of
the current angle. For every nonzero twist count it takes the value minus one fifth
somewhere on the band. A sliced diagram of such a twist requires a change of representative.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Twist

open CategoryTheory Set

theorem pictureArea_param (n : ℤ) (p : ℝ × ℝ) :
    pictureArea (picture (fderiv ℝ (param n) p (1,0))) (picture (fderiv ℝ (param n) p (0,1))) =
      cosine n p.2 / 5 := by
  rw [fderiv_param]
  simp [pictureArea,picture,differential]
  ring

theorem exists_cosine_eq_neg_one {n : ℤ} (hn : n ≠ 0) :
    ∃ z ∈ Icc (0 : ℝ) 1, cosine n z = -1 := by
  have h₀ : angle n 0 = 0 := by rw [angle,crossingTime_bottom (by norm_num),mul_zero]
  have h₁ : angle n 1 = n*(2*Real.pi) := by rw [angle,crossingTime_top (by norm_num),mul_one]
  have hc := (smooth_angle n).continuous.continuousOn (s := Icc (0 : ℝ) 1)
  rcases lt_or_gt_of_ne hn with h|h
  · have hi : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hm : -Real.pi ∈ Icc (angle n 1) (angle n 0) := by
      rw [h₀,h₁]
      exact ⟨by nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) Real.pi_pos.le,Real.pi_pos],
        neg_nonpos.mpr Real.pi_pos.le⟩
    obtain ⟨z,hz,ha⟩ := intermediate_value_Icc' zero_le_one hc hm
    exact ⟨z,hz,by rw [cosine,ha,Real.cos_neg,Real.cos_pi]⟩
  · have hi : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hm : Real.pi ∈ Icc (angle n 0) (angle n 1) := by
      rw [h₀,h₁]
      exact ⟨Real.pi_pos.le,by nlinarith [mul_nonneg (sub_nonneg.mpr hi) Real.pi_pos.le,Real.pi_pos]⟩
    obtain ⟨z,hz,ha⟩ := intermediate_value_Icc zero_le_one hc hm
    exact ⟨z,hz,by rw [cosine,ha,Real.cos_pi]⟩

theorem band_isBlackboard_iff (n : ℤ) (dir : Base) : (band n dir).IsBlackboard ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨z,hz,hc⟩ := exists_cosine_eq_neg_one hn
    have hp := h (0,z) ⟨⟨le_rfl,zero_le_one⟩,hz⟩
    change 0 < pictureArea (picture (fderiv ℝ (param n) (0,z) _)) (picture (fderiv ℝ (param n) (0,z) (0,1))) at hp
    rw [pictureArea_param] at hp
    norm_num [hc] at hp
  · rintro rfl p _
    change 0 < pictureArea (picture (fderiv ℝ (param 0) p _)) (picture (fderiv ℝ (param 0) p (0,1)))
    rw [pictureArea_param]
    norm_num [cosine,angle]

/-- The canonical helicoid with any nonzero integral twist has no standard projection
in its supplied parametrization. -/
theorem not_nonempty_standardProjection {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (a : SignedColor C) {n : ℤ} (hn : n ≠ 0) :
    ¬Nonempty (StandardProjection (coloredTangle n a).val) := by
  rintro ⟨D⟩
  exact hn ((band_isBlackboard_iff n (strandStart a)).mp (D.band_blackboard (0 : Fin 1)))

end Turaev94.RibbonGraphs.Twist
