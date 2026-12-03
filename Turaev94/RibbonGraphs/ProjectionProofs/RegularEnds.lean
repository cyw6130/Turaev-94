/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CollarTangents

/-!
# Simultaneous regularity at the ends of all bands

A free end is already transverse to its boundary plane. At a coupon end the height
belongs to the open slab, and immersion makes the bad parameters for zero tilted
height velocity a null set. Intersecting these conditions for the finite set of
marked ends rules out endpoint extrema in the critical-point test.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open MeasureTheory Set
open scoped ContDiff

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem band_end_height {b : Fin G.bands} {e : Base} :
    (∃ i, G.ends (b,e) = .input i) ∨ (∃ j, G.ends (b,e) = .output j) ∨
      (G.coreCurve (.inl b) e.coordinate).2.2 ∈ Ioo 0 1 := by
  cases he : G.ends (b,e) with
  | input i => exact Or.inl ⟨i, rfl⟩
  | output j => exact Or.inr (Or.inl ⟨j, rfl⟩)
  | coupon q side i =>
    right; right
    have hb : G.coreCurve (.inl b) e.coordinate ∈ (G.band b).base e := ⟨1/2, by norm_num, rfl⟩
    have hmem := (G.band_coupon b q _).mpr ⟨e, side, i, he, hb⟩
    exact G.coupon_interior q hmem.2

private theorem ae_band_end_regular (b : Fin G.bands) (e : Base) :
    ∀ᵐ a : ℝ × ℝ, deriv (G.tiltedHeight a (.inl b)) e.coordinate ≠ 0 := by
  let t := e.coordinate
  have ht : t ∈ Icc (0 : ℝ) 1 := by cases e <;> norm_num [t, Base.coordinate]
  let r : G.Strand := .inl b
  let c := G.coreCurve r
  let x v := (c v).1
  let y v := (c v).2.1
  let z v := (c v).2.2
  let width := z t * (1 - z t)
  have coeff : deriv z t ≠ 0 ∨ width * deriv x t ≠ 0 ∨ width * deriv y t ≠ 0 := by
    rcases G.band_end_height (b := b) (e := e) with free | free | h
    · exact Or.inl (G.deriv_heightFunction_ne_zero_of_free (.inl free))
    · exact Or.inl (G.deriv_heightFunction_ne_zero_of_free (.inr free))
    · have hw : width ≠ 0 := mul_ne_zero h.1.ne' (sub_pos.mpr h.2).ne'
      rcases G.core_velocity_ne_zero ⟨r,t,ht⟩ with h | h | h
      · exact Or.inr (Or.inl (mul_ne_zero hw h))
      · exact Or.inr (Or.inr (mul_ne_zero hw h))
      · exact Or.inl h
  have hz : MapsTo z (Icc 0 1) (Icc 0 1) := by
    intro v hv
    have hs : c v ∈ G.support := Or.inl (Or.inl (mem_iUnion.mpr ⟨b, mem_image_of_mem _
      (show ((1/2 : ℝ), v) ∈ unitSquare from ⟨by norm_num, hv⟩)⟩))
    exact G.in_slab _ hs
  have hc := G.contDiff_coreCurve r
  filter_upwards [HeightTilt.ae_affine_ne_zero _ _ _ coeff] with a ha
  let u v := a.1 * x v + a.2 * y v
  have du : HasDerivAt u (a.1 * deriv x t + a.2 * deriv y t) t :=
    ((hc.fst.differentiable (by decide) t).hasDerivAt.const_mul a.1).add
      ((hc.snd.fst.differentiable (by decide) t).hasDerivAt.const_mul a.2)
  have eq : G.tiltedHeight a r = fun v ↦ HeightTilt.height (u v) (z v) := by
    funext v
    simp only [tiltedHeight, HeightTilt.endpoint_apply, u, x, y, z, c]
  change deriv (G.tiltedHeight a r) t ≠ 0
  rw [eq, HeightTilt.deriv_height_of_mapsTo du.differentiableAt
    (hc.snd.snd.differentiable (by decide) t) ht (uniqueDiffOn_Icc_zero_one t ht) hz, du.deriv]
  apply mul_ne_zero (HeightTilt.factor_pos _ (hz ht)).ne'
  change deriv z t + width * (a.1 * deriv x t + a.2 * deriv y t) ≠ 0
  intro he
  apply ha
  linear_combination he

/-- Almost every tilt is simultaneously regular at every band end, including coupon ports. -/
theorem ae_tiltedHeight_regular_ends :
    ∀ᵐ a : ℝ × ℝ, ∀ (b : Fin G.bands) (e : Base),
      deriv (G.tiltedHeight a (.inl b)) e.coordinate ≠ 0 := by
  apply ae_all_iff.mpr
  intro b
  filter_upwards [G.ae_band_end_regular b .bottom, G.ae_band_end_regular b .top] with a hb ht e
  cases e with
  | bottom => exact hb
  | top => exact ht

/-- Almost every tilt makes every critical parameter interior and nondegenerate. -/
theorem ae_tiltedHeight_critical :
    ∀ᵐ a : ℝ × ℝ, ∀ p : G.CorePoint, deriv (G.tiltedHeight a p.1) p.2.val = 0 →
      G.InteriorParameter p ∧ deriv (deriv (G.tiltedHeight a p.1)) p.2.val ≠ 0 := by
  filter_upwards [G.ae_tiltedHeight_regular_ends, G.ae_nondegenerate_tiltedHeight]
    with a he hm p hc
  have hi : G.InteriorParameter p := by
    obtain ⟨b | ann, t⟩ := p
    · have ht : t.val ∈ Icc (0 : ℝ) 1 := t.property
      refine ⟨ht.1.lt_of_ne (fun h ↦ he b .bottom ?_), ht.2.lt_of_ne (fun h ↦ he b .top ?_)⟩
      · change deriv (G.tiltedHeight a (.inl b)) 0 = 0
        exact h ▸ hc
      · change deriv (G.tiltedHeight a (.inl b)) 1 = 0
        exact h ▸ hc
    · trivial
  exact ⟨hi, hm p hi hc⟩

end Turaev94.RibbonGraphs.RibbonSurface
