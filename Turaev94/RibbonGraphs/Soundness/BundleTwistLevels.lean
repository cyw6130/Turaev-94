/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistHalves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Turaev94.RibbonGraphs.RealizationProofs.CurlCritical
import Turaev94.RibbonGraphs.RealizationProofs.CrossingGeometry

/-!
# The two crossing levels of each orbiting tail strand

The horizontal displacement increases from zero to the full block width
and then decreases to zero. Each slot crosses the head exactly twice, in
ascending order on the outward passage and descending order on the return.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.BundleTwist

open Set Twist

def advance (k : ℕ) (z : ℝ) := offset k * (1 - Real.cos (angle 1 z))

theorem smooth_advance (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (advance k) :=
  contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp (smooth_angle 1)))

private theorem half_angle : angle 1 (1/2) = Real.pi := by
  rw [angle,(crossingTime_eq_half_iff (1/2)).mpr rfl]
  push_cast
  ring

private theorem angle_between {z : ℝ} {u v : ℝ} (hu : u ∈ Icc (1/4:ℝ) (3/4)) (hv : v ∈ Icc (1/4:ℝ) (3/4))
    (h : z ∈ Ioo u v) : angle 1 u < angle 1 z ∧ angle 1 z < angle 1 v := by
  have hz : z ∈ Icc (1/4:ℝ) (3/4) := ⟨hu.1.trans h.1.le,h.2.le.trans hv.2⟩
  simp only [angle,Int.cast_one,one_mul]
  have mono := Curl.crossingTime_strictMonoOn
  exact ⟨mul_lt_mul_of_pos_left (mono hu hz h.1) (by positivity),
    mul_lt_mul_of_pos_left (mono hz hv h.2) (by positivity)⟩

theorem sin_outward {z : ℝ} (h : z ∈ Ioo (1/4:ℝ) (1/2)) : 0 < Real.sin (angle 1 z) := by
  obtain ⟨l,r⟩ := angle_between (by norm_num : (1/4:ℝ) ∈ Icc (1/4) (3/4))
    (by norm_num : (1/2:ℝ) ∈ Icc (1/4) (3/4)) h
  rw [half_angle] at r
  exact Real.sin_pos_of_pos_of_lt_pi (by rw [show angle 1 (1/4) = 0 by rw [angle,crossingTime_bottom le_rfl,mul_zero]] at l; exact l) r

theorem sin_return {z : ℝ} (h : z ∈ Ioo (1/2:ℝ) (3/4)) : Real.sin (angle 1 z) < 0 := by
  obtain ⟨l,r⟩ := angle_between (by norm_num : (1/2:ℝ) ∈ Icc (1/4) (3/4))
    (by norm_num : (3/4:ℝ) ∈ Icc (1/4) (3/4)) h
  rw [half_angle] at l
  have r' : angle 1 z < 2*Real.pi := by simpa [angle,crossingTime_top le_rfl] using r
  have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr l) (by linarith : angle 1 z - Real.pi < Real.pi)
  simpa using hpos

theorem deriv_advance (k : ℕ) (z : ℝ) :
    deriv (advance k) z = offset k * (Real.sin (angle 1 z) * (2*Real.pi * deriv crossingTime z)) := by
  have ang : HasDerivAt (angle 1) (2*Real.pi * deriv crossingTime z) z := by
    unfold angle
    simpa only [Int.cast_one,one_mul] using
      ((contDiff_crossingTime.differentiable (by decide) z).hasDerivAt.const_mul (2*Real.pi))
  have der := (((hasDerivAt_const z (1:ℝ)).sub ang.cos).const_mul (offset k)).deriv
  unfold advance
  convert der using 1
  ring

theorem outward_strict (k : ℕ) : StrictMonoOn (advance k) (Icc (1/4) (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (smooth_advance k).continuous.continuousOn
  rw [interior_Icc]
  intro z hz
  rw [deriv_advance]
  have hs := sin_outward hz
  have hd := Curl.crossingTime_deriv_pos ⟨hz.1,by linarith [hz.2]⟩
  unfold offset
  positivity

theorem return_strict (k : ℕ) : StrictAntiOn (advance k) (Icc (1/2) (3/4)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (smooth_advance k).continuous.continuousOn
  rw [interior_Icc]
  intro z hz
  rw [deriv_advance]
  have hs := sin_return hz
  have hd := Curl.crossingTime_deriv_pos ⟨by linarith [hz.1],hz.2⟩
  apply mul_neg_of_pos_of_neg (by dsimp [offset]; positivity)
  exact mul_neg_of_neg_of_pos hs (by positivity)

private theorem advance_outside (k : ℕ) {z : ℝ} (h : z ≤ 1/4 ∨ 3/4 ≤ z) : advance k z = 0 := by
  simp [advance,(show Real.cos (angle 1 z) = 1 from (boundary_angle 1 h).1)]

private theorem advance_middle (k : ℕ) : advance k (1/2) = k+1 := by
  rw [advance,half_angle,Real.cos_pi,offset]
  ring

theorem exists_level (k : ℕ) (outward : Bool) (j : Fin k) :
    ∃ z ∈ (if outward then Ioo (1/4:ℝ) (1/2) else Ioo (1/2:ℝ) (3/4)), advance k z = j.val+1 := by
  have u : (j.val:ℝ)+1 < k+1 := by exact_mod_cast (Nat.add_lt_add_right j.isLt 1)
  have l : (0:ℝ) < j.val+1 := by positivity
  cases outward with
  | true =>
    have hit := intermediate_value_Icc (by norm_num : (1/4:ℝ) ≤ 1/2) (smooth_advance k).continuous.continuousOn
    obtain ⟨z,hz,he⟩ := hit (show (j.val:ℝ)+1 ∈ _ by
      rw [advance_outside k (.inl le_rfl),advance_middle]; exact ⟨l.le,u.le⟩)
    exact ⟨z,⟨lt_of_le_of_ne hz.1 (by rintro rfl; rw [advance_outside k (.inl le_rfl)] at he; linarith),
      lt_of_le_of_ne hz.2 (by rintro rfl; rw [advance_middle] at he; linarith)⟩,he⟩
  | false =>
    have hit := intermediate_value_Icc' (by norm_num : (1/2:ℝ) ≤ 3/4) (smooth_advance k).continuous.continuousOn
    obtain ⟨z,hz,he⟩ := hit (show (j.val:ℝ)+1 ∈ _ by
      rw [advance_outside k (.inr le_rfl),advance_middle]; exact ⟨l.le,u.le⟩)
    exact ⟨z,⟨lt_of_le_of_ne hz.1 (by rintro rfl; rw [advance_middle] at he; linarith),
      lt_of_le_of_ne hz.2 (by rintro rfl; rw [advance_outside k (.inr le_rfl)] at he; linarith)⟩,he⟩

def crossingLevel (k : ℕ) (outward : Bool) (j : Fin k) := (exists_level k outward j).choose

theorem crossingLevel_spec (k : ℕ) (outward : Bool) (j : Fin k) :
    crossingLevel k outward j ∈ (if outward then Ioo (1/4:ℝ) (1/2) else Ioo (1/2:ℝ) (3/4)) ∧
      advance k (crossingLevel k outward j) = j.val+1 := (exists_level k outward j).choose_spec

theorem advance_eq_iff (k : ℕ) (j : Fin k) (z : ℝ) :
    advance k z = j.val+1 ↔ z = crossingLevel k true j ∨ z = crossingLevel k false j := by
  constructor
  · intro h
    have hz : z ∈ Ioo (1/4:ℝ) (3/4) := by
      by_contra he
      have wall : z ≤ 1/4 ∨ 3/4 ≤ z := by simpa only [mem_Ioo,not_and_or,not_lt] using he
      rw [advance_outside k wall] at h
      linarith [show (0:ℝ) ≤ j.val by positivity]
    rcases le_total z (1/2) with l|r
    · exact .inl ((outward_strict k).injOn ⟨hz.1.le,l⟩ (Ioo_subset_Icc_self (crossingLevel_spec k true j).1)
        (h.trans (crossingLevel_spec k true j).2.symm))
    · exact .inr ((return_strict k).injOn ⟨r,hz.2.le⟩ (Ioo_subset_Icc_self (crossingLevel_spec k false j).1)
        (h.trans (crossingLevel_spec k false j).2.symm))
  · rintro (rfl|rfl) <;> exact (crossingLevel_spec ..).2

theorem crossingLevel_outward_mono (k : ℕ) : StrictMono (crossingLevel k true) := by
  intro j l h
  apply (outward_strict k).lt_iff_lt (Ioo_subset_Icc_self (crossingLevel_spec k true j).1)
    (Ioo_subset_Icc_self (crossingLevel_spec k true l).1) |>.mp
  rw [(crossingLevel_spec ..).2,(crossingLevel_spec ..).2]
  exact_mod_cast Nat.add_lt_add_right h 1

theorem crossingLevel_return_anti (k : ℕ) : StrictAnti (crossingLevel k false) := by
  intro j l h
  apply (return_strict k).lt_iff_gt (Ioo_subset_Icc_self (crossingLevel_spec k false j).1)
    (Ioo_subset_Icc_self (crossingLevel_spec k false l).1) |>.mp
  rw [(crossingLevel_spec ..).2,(crossingLevel_spec ..).2]
  exact_mod_cast Nat.add_lt_add_right h 1

end Turaev94.RibbonGraphs.BundleTwist
