/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Crossing
import Turaev94.RibbonGraphs.RealizationProofs.OrientedTransport
public import Turaev94.RibbonGraphs.Juxtaposition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Normalizing the depth of a model crossing

A positive depth ratio is realized by multiplying the ambient depth by an
exponential, with a smooth height cutoff. Both boundary planes are fixed
throughout. The endpoint sends the full parametrized bands to the prescribed
bands, including their orientations and directed bases.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Crossing

open CategoryTheory Set LateralPlacement
open scoped ContDiff

noncomputable section

def dilateDepth (k τ : ℝ) (p : Space) : Space :=
  (p.1, Real.exp (τ * profile (1/4) p.2.2 * k) * p.2.1, p.2.2)

theorem contDiff_dilateDepth (k : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ dilateDepth k p.1 p.2) := by
  unfold dilateDepth profile
  fun_prop

theorem dilateDepth_neg (k τ : ℝ) (p : Space) : dilateDepth k (-τ) (dilateDepth k τ p) = p := by
  obtain ⟨x, y, z⟩ := p
  simp only [dilateDepth, neg_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- A boundary-plane-fixing dilation with logarithmic scale `k` in the crossing region. -/
def depthIsotopy (k : ℝ) : AmbientIsotopy where
  forward p := dilateDepth k p.1 p.2
  backward p := dilateDepth k (-p.1) p.2
  smooth := contDiff_dilateDepth k
  smooth_inv := (contDiff_dilateDepth k).comp (contDiff_fst.neg.prodMk contDiff_snd)
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv τ _ p _ := dilateDepth_neg k τ p
  right_inv τ _ p _ := by simpa only [neg_neg] using dilateDepth_neg k (-τ) p
  start p _ := by simp only [dilateDepth, zero_mul, Real.exp_zero, one_mul]
  fixed τ _ p hp := by
    have h : profile (1/4) p.2.2 = 0 := by
      rcases hp with hz | hz
      · exact profile_lower (by norm_num) (by rw [hz]; norm_num)
      · exact profile_upper (by norm_num) (by rw [hz]; norm_num)
    simp only [dilateDepth, h, mul_zero, zero_mul, Real.exp_zero, one_mul]

private theorem dilate_crossingDepth {d e : ℝ} (hd : d ≠ 0) (h : 0 < e/d) (i : Fin 2) (z : ℝ) :
    Real.exp (profile (1/4) z * Real.log (e/d)) * crossingDepth d i z = crossingDepth e i z := by
  by_cases lo : z ≤ 1/4
  · simp only [crossingDepth, crossingTime_bottom lo, mul_zero, zero_mul, ite_self]
  by_cases hi : 3/4 ≤ z
  · simp only [crossingDepth, crossingTime_top hi, sub_self, mul_zero, ite_self]
  rw [profile_middle (by norm_num) (le_of_not_ge lo) (by linarith), one_mul, Real.exp_log h]
  by_cases eq : i = 0
  · simp only [crossingDepth, eq, ↓reduceIte, mul_zero]
  · simp only [crossingDepth, eq, ↓reduceIte]
    field_simp

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {d e : ℝ} {hd : d ≠ 0} {he : e ≠ 0}

/-- The normalization carries both actual band charts at every parameter value. -/
theorem depthIsotopy_band (h : 0 < e/d) (a b : SignedColor C) (i : Fin 2) (p : ℝ × ℝ) :
    (depthIsotopy (Real.log (e/d))).endpoint (((crossingTangle d hd a b).val.surface.band i).param p) =
      ((crossingTangle e he a b).val.surface.band i).param p := by
  rcases p with ⟨u, z⟩
  change dilateDepth (Real.log (e/d)) 1 (shiftedParam i _ _ (u,z)) = shiftedParam i _ _ (u,z)
  rw [shiftedParam_apply, shiftedParam_apply]
  simp only [dilateDepth, one_mul, dilate_crossingDepth hd h]

theorem ambientIsotopic_of_depth_ratio_pos (h : 0 < e/d) (a b : SignedColor C) :
    AmbientIsotopic (crossingTangle d hd a b).val (crossingTangle e he a b).val := by
  let I := depthIsotopy (Real.log (e/d))
  have charts (i : Fin 2) : EqOn (I.endpoint ∘ ((crossingTangle d hd a b).val.surface.band i).param)
      ((crossingTangle e he a b).val.surface.band i).param unitSquare :=
    fun _ _ ↦ depthIsotopy_band h a b i _
  refine ⟨I, ⟨{
    bands := Equiv.refl _
    coupons := Equiv.refl _
    annuli := Equiv.refl _
    band_surface := fun i ↦ I.image_orientedSupport (fun p hp ↦
      (crossingTangle d hd a b).val.surface.in_slab p
        (Or.inl (Or.inl (mem_iUnion.mpr ⟨i, hp⟩)))) (charts i)
    band_bases := fun i ↦ ⟨Equiv.refl _, rfl, SmoothPatch.image_base_of_endpoint (charts i)⟩
    band_color := fun _ ↦ rfl
    annulus_surface := fun i ↦ i.elim0
    annulus_direction := fun i ↦ i.elim0
    annulus_color := fun i ↦ i.elim0
    coupon_surface := fun i ↦ i.elim0
    coupon_bases := fun i ↦ i.elim0
    coupon_attachments := fun i ↦ i.elim0
    coupon_boundary := fun i ↦ i.elim0
    coupon_color := fun i ↦ i.elim0 }⟩⟩

/-- The magnitude of a nonzero depth does not affect the crossing class. -/
theorem isotopyClass_eq_of_signOfDepth_eq (hs : signOfDepth d = signOfDepth e)
    (a b : SignedColor C) :
    (crossingTangle d hd a b).val.isotopyClass = (crossingTangle e he a b).val.isotopyClass := by
  have pos : 0 < e / d := by
    rcases lt_or_gt_of_ne hd with h | h <;> rcases lt_or_gt_of_ne he with k | k
    · exact div_pos_of_neg_of_neg k h
    · simp only [signOfDepth, not_lt_of_gt h, k, ↓reduceIte] at hs
      cases hs
    · simp only [signOfDepth, h, not_lt_of_gt k, ↓reduceIte] at hs
      cases hs
    · exact div_pos k h
  exact (ambientIsotopic_of_depth_ratio_pos pos a b).isotopyClass_eq

end

end Turaev94.RibbonGraphs.Crossing
