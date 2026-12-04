/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.YangBaxterCharts

/-!
# Relative isotopy between the two staged three-crossing diagrams

At the intermediate seams we raise the ribbons to distinct depths using
their disjoint picture intervals. Elsewhere the crossing already separates
the depths. The middle horizontal shear can now exchange the two schedules
on all three bands at once.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint.Exchange

open Set CategoryTheory LateralPlacement
open scoped ContDiff

noncomputable section

private def extra (z : ℝ) := profile (1/32) z * Real.smoothTransition (1-8*liftHeight z)

private theorem smooth_extra : ContDiff ℝ ∞ extra := by unfold extra profile; fun_prop

private theorem extra_collar : ∃ δ : ℝ, 0 < δ ∧ ∀ z, z < δ ∨ 1-δ < z → extra z = 0 := by
  refine ⟨1/64,by norm_num,fun z h ↦ ?_⟩
  rcases h with h|h
  · rw [extra, profile_lower (by norm_num) (by linarith),zero_mul]
  · rw [extra, profile_upper (by norm_num) (by linarith),zero_mul]

private theorem positive {z : ℝ} (hz : z ∈ Icc (1/8 : ℝ) (15/16)) :
    0 < liftHeight z + extra z := by
  rcases (liftHeight_nonneg z).eq_or_lt with h|h
  · rw [← h,extra,← h,profile_middle (by norm_num) (by linarith [hz.1]) (by linarith [hz.2])]
    norm_num [Real.smoothTransition.one_of_one_le]
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (profile_nonneg ..) (Real.smoothTransition.nonneg _))

private theorem raise (r : Bool) :
    ∃ d : DepthTranslation, ∀ i z, z ∈ Icc 0 1 → ∀ u ∈ Icc (0:ℝ) 1,
      d.offset (position r i z + u/5,z) = i.val * extra z := by
  let A := Icc (0:ℝ) 1 ∩ liftHeight ⁻¹' Iic (1/8)
  apply BraidStrips.exists_depth_translation (position r) (fun i ↦ (smooth_position r i).continuous)
    (fun i ↦ i.val) smooth_extra extra_collar
    (A := A) (isCompact_Icc.inter_right (isClosed_Iic.preimage smooth_liftHeight.continuous))
  · intro z hz off
    have h : 1/8 < liftHeight z := lt_of_not_ge (fun h ↦ off ⟨hz,h⟩)
    rw [extra,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]
  · exact fun _ h ↦ separated r h.2

private theorem stable (i : Fin 3) (z : ℝ) (hz : z ∉ Icc (1/8:ℝ) (15/16)) :
    position true i z = position false i z := by
  by_cases lo : z ≤ 1/8
  · rw [(bottom true i lo).1,(bottom false i lo).1]
  · have hi : 15/16 ≤ z := le_of_not_ge (fun h ↦ hz ⟨(le_of_not_ge lo),h⟩)
    rw [(top true i hi).1,(top false i hi).1]

/-- The ambient shear carries the three full parameter squares to the other
resolution, with the same original band labels and fixed boundary planes. -/
theorem exists_chart_isotopy :
    ∃ I : AmbientIsotopy, ∀ (i : Fin 3) (u z : ℝ), u ∈ Icc 0 1 → z ∈ Icc 0 1 →
      I.endpoint (position true i z + u/5,i.val * liftHeight z,z) =
        (position false i z + u/5,i.val * liftHeight z,z) := by
  let y (i : Fin 3) (z : ℝ) := (i.val : ℝ) * (liftHeight z + extra z)
  obtain ⟨d,hd⟩ := raise true
  obtain ⟨e,he⟩ := raise false
  obtain ⟨J,hJ⟩ := BraidStrips.exists_horizontal_isotopy
    (y := y) (fun _ ↦ continuous_const.mul (smooth_liftHeight.continuous.add smooth_extra.continuous))
    (smooth_position true) (smooth_position false) (A := Icc (1/8:ℝ) (15/16)) isCompact_Icc
    (fun _ hz _ _ h ↦ Fin.ext (Nat.cast_injective (mul_right_cancel₀ (positive hz).ne' h)))
    stable (fun i z hz ↦ stable i z (by rcases hz with rfl|rfl <;> norm_num))
  refine ⟨(d.isotopy.trans J).trans e.isotopy.symm,?_⟩
  intro i u z hu hz
  let p := position true i z + u/5
  let q := position false i z + u/5
  have low : d.isotopy.endpoint (p,i.val*liftHeight z,z) = (p,y i z,z) := by
    change (_,i.val*liftHeight z + 1*d.offset (p,z),_) = _
    rw [hd i z hz u hu,one_mul]
    dsimp only [y]
    rw [mul_add]
  have hi : e.isotopy.symm.endpoint (q,y i z,z) = (q,i.val*liftHeight z,z) := by
    change (_,y i z + (-1)*e.offset (q,z),_) = _
    rw [he i z hz u hu]
    unfold y
    congr 2
    ring
  change e.isotopy.symm.endpoint (J.endpoint (d.isotopy.endpoint _)) = _
  rw [low,hJ i (u/5) z]
  exact hi

/-- The two staged braids are ambient isotopic for arbitrary signed labels. -/
theorem ambientIsotopic {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (a b c : SignedColor C) : AmbientIsotopic (surface true a b c) (surface false a b c) := by
  obtain ⟨I,hI⟩ := exists_chart_isotopy
  apply BraidStrips.ambientIsotopic_of_band_charts (G := surface true a b c) (H := surface false a b c) I (Equiv.refl _) rfl rfl rfl rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  intro i ⟨u,z⟩ hz
  change I.endpoint (((surface true a b c).surface.band i).param (u,z)) =
    ((surface false a b c).surface.band i).param (u,z)
  change Fin 3 at i
  rw [chart true a b c i u z,chart false a b c i u z]
  exact hI i u z hz.1 hz.2

end

end Turaev94.RibbonGraphs.TriplePoint.Exchange
