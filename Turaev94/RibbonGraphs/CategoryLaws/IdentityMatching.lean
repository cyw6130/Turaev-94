/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.IdentityOrientation
public import Turaev94.RibbonGraphs.CategoryLaws.CollarStretch
import Turaev94.RibbonGraphs.CategoryLaws.StretchedBand
import Turaev94.RibbonGraphs.CategoryLaws.PortTransport
import Turaev94.RibbonGraphs.CategoryLaws.MatchingSupport
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Decorated matching for a vertical collar extension

The collar stretch acts affinely on all old annuli and coupons. For a band
its transverse half-spaces extend through exactly its incident free slots.
Transporting the ordered ports then recovers its directed pair of bases.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

private theorem image_tangent_eq {e : Base} {d : ℝ} (J : CollarStretch e d)
    (P : SmoothPatch) (far : ∀ x ∈ P.support, d < e.inwardHeight x.2.2) :
    J.isotopy.tangentEndpoint '' P.orientedSupport = compressTangent e.graphOffset '' P.orientedSupport := by
  apply image_congr
  rintro ⟨_,w⟩ ⟨p,hp,rfl,_⟩
  exact J.tangentEndpoint_eq _ _ (far _ (mem_image_of_mem _ hp))

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s : List (SignedColor C)} {G L : ColoredRibbonSurface C r s}

/-- The indicated collar extension of all decorated pieces realizes the original isotopy class. -/
theorem ambientIsotopic_of_vertical_extension (e : Base)
    (bands : Fin G.surface.bands ≃ Fin L.surface.bands)
    (annuli : Fin G.surface.annuli ≃ Fin L.surface.annuli)
    (coupons : Fin G.surface.coupons ≃ Fin L.surface.coupons)
    (band : ∀ b, (L.surface.band (bands b)).orientedSupport =
      compressTangent e.graphOffset '' (G.surface.band b).orientedSupport ∪
      compressTangent e.identityOffset '' G.surface.verticalExtension e b)
    (color : ∀ b, G.bandColor b = L.bandColor (bands b))
    (annulus : ∀ a, (L.surface.annulus (annuli a)).orientedSupport =
      compressTangent e.graphOffset '' (G.surface.annulus a).orientedSupport ∧
      (L.surface.annulus (annuli a)).directedBoundary =
      compressHeight e.graphOffset '' (G.surface.annulus a).directedBoundary ∧
      L.annulusColor (annuli a) = G.annulusColor a)
    (coupon : ∀ q, CompressedCoupon G L e.graphOffset q (coupons q)) : AmbientIsotopic G L := by
  obtain ⟨δ,hδ,hδ',collar⟩ := G.surface.exists_piece_collar e
  let d := δ/2
  have hd : 0 < d := half_pos hδ
  have hd' : d ≤ 1 := by dsimp [d]; linarith
  obtain ⟨J⟩ := CollarStretch.nonempty e hd hd'
  have near (p : Space) (hs : p ∈ slab) (h : e.inwardHeight p.2.2 < 2*d) :=
    collar p hs (by rw [← e.inwardHeight_eq_abs hs]; unfold d at h; linarith)
  have ob (b : Fin G.surface.bands) : J.isotopy.tangentEndpoint '' (G.surface.band b).orientedSupport =
      (L.surface.band (bands b)).orientedSupport := by
    rw [band]
    apply J.image_oriented_collar hd hd' _ (G.surface.bandSlot e b)
    · rintro ⟨_,w⟩ ⟨p,hp,rfl,_⟩
      exact G.surface.in_slab _ (G.surface.band_subset b (mem_image_of_mem _ hp))
    · exact fun p w hs hh ↦ (near p hs hh).1 b w
  have far_a (a : Fin G.surface.annuli) (p : Space) (hp : p ∈ (G.surface.annulus a).support) :
      d < e.inwardHeight p.2.2 := by
    by_contra! hn
    exact (near p (G.surface.in_slab _ (G.surface.annulus_subset a hp)) (by linarith)).2.1 a hp
  have far_q (q : Fin G.surface.coupons) (p : Space) (hp : p ∈ (G.surface.coupon q).support) :
      d < e.inwardHeight p.2.2 := by
    by_contra! hn
    exact (near p (G.surface.in_slab _ (G.surface.coupon_subset q hp)) (by linarith)).2.2 q hp
  have attachments (q : Fin G.surface.coupons) (side : Base) :
      (G.surface.attachmentImages q side).map (J.isotopy.endpoint '' ·) = L.surface.attachmentImages (coupons q) side := by
    rw [← (coupon q).attachments]
    apply List.map_congr_left
    intro S hS
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hS
    apply image_congr
    rintro _ ⟨u,hu,rfl⟩
    apply J.endpoint_eq _ (le_of_lt (far_q q _ ((G.surface.coupon q).base_subset_support side _)))
    exact ⟨u, ⟨(G.surface.interval q side i).left_pos.le.trans hu.1,
      hu.2.trans (G.surface.interval q side i).right_lt_one.le⟩,rfl⟩
  refine ⟨J.isotopy,⟨{
    bands := bands, annuli := annuli, coupons := coupons
    band_surface := ob
    band_bases := fun b ↦ ?_
    band_color := color
    annulus_surface := fun a ↦ (image_tangent_eq J _ (far_a a)).trans (annulus a).1.symm
    annulus_direction := fun a ↦ ?_
    annulus_color := fun a ↦ (annulus a).2.2.symm
    coupon_surface := fun q ↦ (image_tangent_eq J _ (far_q q)).trans (coupon q).orientation
    coupon_bases := fun q side ↦ ?_
    coupon_attachments := attachments
    coupon_boundary := fun q ↦ (coupon q).boundary
    coupon_color := fun q ↦ (coupon q).color }⟩⟩
  · apply J.isotopy.image_band_bases_of_support G L coupons attachments (fun q ↦ (coupon q).boundary)
    obtain ⟨_,_,hv,_⟩ := G.surface.orientation
    obtain ⟨_,_,hw,_⟩ := L.surface.orientation
    exact J.isotopy.image_support_of_oriented (hv b) (hw _) (ob b)
  · rw [(annulus a).2.1]
    exact image_congr fun x hx ↦ J.endpoint_eq _ (far_a a x ((G.surface.annulus a).base_subset_support _ hx)).le
  · rw [← (coupon q).bases]
    exact image_congr fun x hx ↦ J.endpoint_eq _ (far_q q x ((G.surface.coupon q).base_subset_support _ hx)).le

end Turaev94.RibbonGraphs

