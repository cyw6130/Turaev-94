/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.IsotopySurface
public import Turaev94.RibbonGraphs.Projection

/-!
# Colored realizations at intermediate times of a deformation

Moving all charts by a collared ambient isotopy preserves the ordered coupon
inputs and outputs and their morphism colors. Stopping a smooth path at any
time gives the same matching construction at that time.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set CategoryTheory

noncomputable section

variable (I : AmbientIsotopy)

private theorem mul_mem_unit {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    a*b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_mul_of_nonneg_right ha.2 hb.1).trans
    (by rw [one_mul]; exact hb.2)⟩

/-- Restrict the time interval to its initial segment and rescale back to unit length. -/
def atTime (τ : ℝ) (hτ : τ ∈ Icc 0 1) : AmbientIsotopy where
  forward u := I.forward (τ*u.1,u.2)
  backward u := I.backward (τ*u.1,u.2)
  smooth := I.smooth.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  smooth_inv := I.smooth_inv.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  maps_slab t ht := I.maps_slab (τ*t) (by exact mul_mem_unit hτ ht)
  inv_maps_slab t ht := I.inv_maps_slab (τ*t) (by exact mul_mem_unit hτ ht)
  left_inv t ht := I.left_inv (τ*t) (by exact mul_mem_unit hτ ht)
  right_inv t ht := I.right_inv (τ*t) (by exact mul_mem_unit hτ ht)
  start p hp := by rw [mul_zero]; exact I.start p hp
  fixed t ht := I.fixed (τ*t) (by exact mul_mem_unit hτ ht)

theorem atTime_endpoint (τ : ℝ) (hτ) (p : Space) :
    (I.atTime τ hτ).endpoint p = I.forward (τ,p) := by
  change I.forward (τ*1,p) = _
  rw [mul_one]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- The colors of all bands and coupons are carried along with the parametrized pieces. -/
def mapColoredSurface (G : ColoredRibbonSurface C s t) (h : I.Collared) :
    ColoredRibbonSurface C s t where
  surface := I.mapSurface G.surface h
  bandColor := G.bandColor
  annulusColor := G.annulusColor
  input_colors := G.input_colors
  output_colors := G.output_colors
  couponColor := G.couponColor

/-- The geometric image construction provides the matching on the ordered attachment intervals. -/
theorem mapSurface_attachments (G : RibbonSurface k l) (h : I.Collared) (q : Fin G.coupons)
    (e : Base) : (G.attachmentImages q e).map (I.endpoint '' ·) =
      (I.mapSurface G h).attachmentImages q e := by
  simp only [RibbonSurface.attachmentImages,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact image_image I.endpoint (fun x ↦ (G.coupon q).param (x,e.coordinate)) _

/-- Endpoint matching for a deformed graph, including directed annular boundary circles. -/
def matching_mapColoredSurface (G : ColoredRibbonSurface C s t) (h : I.Collared) :
    ColoredMatching I G (I.mapColoredSurface G h) where
  bands := Equiv.refl _
  annuli := Equiv.refl _
  coupons := Equiv.refl _
  band_surface b := I.image_orientedSupport
    (fun p hp ↦ G.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨b,hp⟩)))) (fun _ _ ↦ rfl)
  band_bases b := ⟨Equiv.refl _,rfl,fun e ↦
    SmoothPatch.image_base_of_endpoint (fun _ _ ↦ rfl) e⟩
  band_color _ := rfl
  annulus_surface a := I.image_orientedSupport
    (fun p hp ↦ G.surface.in_slab p (.inl (.inr (mem_iUnion.mpr ⟨a,hp⟩)))) (fun _ _ ↦ rfl)
  annulus_direction a := SmoothPatch.image_base_of_endpoint
    (Q := (I.mapPieces G.surface |>.annulus a).toSmoothPatch) (fun _ _ ↦ rfl) _
  annulus_color _ := rfl
  coupon_surface q := I.image_orientedSupport
    (fun p hp ↦ G.surface.in_slab p (.inr (mem_iUnion.mpr ⟨q,hp⟩))) (fun _ _ ↦ rfl)
  coupon_bases q e := SmoothPatch.image_base_of_endpoint (fun _ _ ↦ rfl) e
  coupon_attachments q e := I.mapSurface_attachments G.surface h q e
  coupon_boundary q e := by
    unfold RibbonSurface.couponBoundary
    apply congrArg List.ofFn
    funext i
    cases e <;> rfl
  coupon_color _ := HEq.rfl

theorem ambientIsotopic_mapColoredSurface (G : ColoredRibbonSurface C s t) (h : I.Collared) :
    AmbientIsotopic G (I.mapColoredSurface G h) :=
  ⟨I,⟨I.matching_mapColoredSurface G h⟩⟩

/-- Equality in the geometric quotient throughout a collared deformation. -/
theorem realization_eq_mapColoredSurface (G : ColoredRibbonSurface C s t) (h : I.Collared)
    {D : StandardProjection G} {E : StandardProjection (I.mapColoredSurface G h)}
    (d : D.SlicedProjection) (e : E.SlicedProjection) : d.realization = e.realization :=
  (I.ambientIsotopic_mapColoredSurface G h).isotopyClass_eq

end

end Turaev94.RibbonGraphs.AmbientIsotopy
