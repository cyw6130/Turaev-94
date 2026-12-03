/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedBendChart
public import Turaev94.RibbonGraphs.Projection

/-!
# The stationary isotopy between the two band charts
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.SlicedBend

open RibbonGraphs Set CategoryTheory

noncomputable section

def reparamPieces (P : RibbonPieces) : RibbonPieces :=
  { P with band := fun i => reparamBand (P.band i) }

theorem pieces_support (P : RibbonPieces) : (reparamPieces P).support = P.support := by
  simp only [RibbonPieces.support, reparamPieces, support_reparam]

/-- Replace the band charts and transport the surface incidences along the equalities of
their supports and bases. -/
def reparamSurface {k l : ℕ} (G : RibbonSurface k l) : RibbonSurface k l where
  toRibbonPieces := reparamPieces G.toRibbonPieces
  arity := G.arity
  ends := G.ends
  interval := G.interval
  ordered := G.ordered
  base_eq i e := (base_reparam _ _).trans (G.base_eq i e)
  disjoint_bands i j hij := by simpa only [reparamPieces, support_reparam] using G.disjoint_bands hij
  disjoint_annuli := G.disjoint_annuli
  disjoint_coupons := G.disjoint_coupons
  band_annulus i j := by simpa only [reparamPieces, support_reparam] using G.band_annulus i j
  coupon_annulus := G.coupon_annulus
  band_coupon i j p := by
    simp only [reparamPieces, support_reparam, base_reparam]
    exact G.band_coupon i j p
  in_slab := (pieces_support G.toRibbonPieces).symm ▸ G.in_slab
  smooth_seams := (pieces_support G.toRibbonPieces).symm ▸ G.smooth_seams
  orientation := by
    obtain ⟨v,hv,hb,ha,hc,he⟩ := G.orientation
    refine ⟨v, (pieces_support G.toRibbonPieces).symm ▸ hv, ?_, ha, hc, (pieces_support G.toRibbonPieces).symm ▸ he⟩
    intro i p hp
    exact (volume_reparam (G.band i) p _).symm ▸
      mul_pos (widthSlope_pos hp.2 hp.1) (hb i (coordinates p) (coordinates_mem hp))
  collars := (pieces_support G.toRibbonPieces).symm ▸ G.collars

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)}

/-- The colors, ordered slots and core directions are inherited by the reparameterization. -/
def reparamColored (G : ColoredRibbonSurface C s t) : ColoredRibbonSurface C s t :=
  { G with surface := reparamSurface G.surface }

theorem reparam_isotopyClass (G : ColoredRibbonSurface C s t) :
    (reparamColored G).isotopyClass = G.isotopyClass := by
  apply AmbientIsotopic.isotopyClass_eq
  refine ⟨AmbientIsotopy.refl, ⟨{
    bands := Equiv.refl _
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    band_surface := fun i => ?_
    band_bases := fun i => ?_
    band_color := fun _ => rfl
    annulus_surface := (ColoredMatching.refl G).annulus_surface
    annulus_direction := (ColoredMatching.refl G).annulus_direction
    annulus_color := fun _ => rfl
    coupon_surface := (ColoredMatching.refl G).coupon_surface
    coupon_bases := (ColoredMatching.refl G).coupon_bases
    coupon_attachments := (ColoredMatching.refl G).coupon_attachments
    coupon_boundary := fun _ e => by cases e <;> rfl
    coupon_color := fun _ => HEq.rfl }⟩⟩
  · rw [AmbientIsotopy.tangentEndpoint_refl, image_id]
    exact orientedSupport_reparam _
  · refine ⟨Equiv.refl _, rfl, fun e => ?_⟩
    exact (Set.image_id' _).trans (base_reparam _ e)

/-- In the new chart the middle trace is a parabola, on the whole real extension.
This gives its tangent and its nondegenerate height extremum without differentiating
the original collar transition functions. -/
theorem core_param (f z : ℝ) (hf : f ≠ 0) (start : Base) (t : ℝ) :
    (reparamBand (Bend.band f z hf start)).param (1/2,t) =
      (3/2 + f*(119/200)*(2*t-1), 0, z+f*(119/200)*(t*(t-1))) := by
  change (3/2 + f*(Bend.radial (width t (1/2))/Bend.normalizer t)*(2*t-1), 0,
    z+f*(Bend.radial (width t (1/2))/Bend.normalizer t)*(t*(t-1))) = _
  rw [radial_midpoint, mul_div_cancel_right₀ _ (Bend.normalizer_pos t).ne']

theorem reparam_blackboard (f z : ℝ) (hf : f ≠ 0) (start : Base) :
    (reparamBand (Bend.band f z hf start)).IsBlackboard := by
  intro p hp
  have h := (volume_reparam (Bend.band f z hf start) p (0,-1,0)).symm ▸
    mul_pos (widthSlope_pos hp.2 hp.1) (Bend.jacobian_pos (z := z) hf (coordinates_mem hp))
  have area (x y : Space) : orientedVolume x y (0,-1,0) = pictureArea (picture x) (picture y) := by
    simp [orientedVolume, pictureArea, picture]
    ring
  rw [area] at h
  exact h

end

end Turaev94.RibbonGraphs.SlicedBend
