/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.FlatBandMatching
import Turaev94.RibbonGraphs.CategoryLaws.LocalizedIsotopy
import Turaev94.RibbonGraphs.CategoryLaws.PortTransport
import Turaev94.RibbonGraphs.CategoryLaws.MatchingSupport
import Turaev94.RibbonGraphs.CategoryLaws.RibbonFamilies
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Decorated matchings stationary on the exterior of the slab

A sufficiently short flat collar preserves all matched bands. Coupons and
old annuli and their partners miss both modified collars, so their point
and tangent maps agree with the original isotopy. Free and coupon ports
identify the starting bases of the matched bands.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory MonoidalCategory
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s : List (SignedColor C)} {G H : ColoredRibbonSurface C r s} {I : AmbientIsotopy}

private theorem germ_outside (I : AmbientIsotopy) (e : Base) {d : ℝ} (hd : 0 < d) (d1 : d < 1)
    {p : Space} (left : d < e.inwardHeight p.2.2) (right : d < e.inwardHeight (I.endpoint p).2.2) :
    (I.flatAt e hd d1).endpoint =ᶠ[𝓝[slab] p] I.endpoint := by
  have A := e.mapInward_germ (isCollarCoordinate_down hd d1.le) p left
  have B := (e.mapInward_germ (isCollarCoordinate_up hd d1.le) (I.endpoint p) right).comp_tendsto
    (I.differentiable_endpoint.continuous.continuousAt (x := p))
  filter_upwards [A.filter_mono nhdsWithin_le_nhds,B.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y ay by' ys
  rw [I.flatAt_endpoint e hd d1 y ys,ay]
  exact by'

/-- A matching admits a smooth extension stationary outside any specified end of the slab. -/
theorem AmbientIsotopic.exists_flat_matching (h : AmbientIsotopic G H) (e : Base) :
    ∃ J : AmbientIsotopy, (∀ t (p : Space), e.inwardHeight p.2.2 ≤ 0 →
      J.forward (t,p) = p ∧ J.backward (t,p) = p) ∧ Nonempty (ColoredMatching J G H) := by
  obtain ⟨I,⟨m⟩⟩ := h
  obtain ⟨a,ha,ca⟩ := G.surface.exists_hasPieceCollar e
  obtain ⟨b,hb,cb⟩ := H.surface.exists_hasPieceCollar e
  let d := min 1 (min a b)/2
  have hd : 0 < d := half_pos (lt_min zero_lt_one (lt_min ha hb))
  have lt : d < min 1 (min a b) := by dsimp only [d]; linarith [lt_min zero_lt_one (lt_min ha hb)]
  have da := lt.trans_le ((min_le_right (1:ℝ) (min a b)).trans (min_le_left ..))
  have db := lt.trans_le ((min_le_right (1:ℝ) (min a b)).trans (min_le_right ..))
  have d1 := lt.trans_le (min_le_left ..)
  let J := I.flatAt e hd d1
  have bands := m.flatAt_band_surface e hd d1 ca cb da db
  obtain ⟨_,_,gb,ga,gq,_⟩ := G.surface.orientation
  obtain ⟨_,_,hb',hA,hQ,_⟩ := H.surface.orientation
  have germ {P Q : SmoothPatch} (Pslab : P.support ⊆ slab) (Qslab : Q.support ⊆ slab)
      (Pfar : ∀ p ∈ P.support, a ≤ e.inwardHeight p.2.2)
      (Qfar : ∀ p ∈ Q.support, b ≤ e.inwardHeight p.2.2)
      (eq : I.endpoint '' P.support = Q.support) (p : Space) (hp : p ∈ P.support) :
      J.endpoint =ᶠ[𝓝[slab] p] I.endpoint :=
    germ_outside I e hd d1 (da.trans_le (Pfar p hp))
      (db.trans_le (Qfar _ (eq ▸ mem_image_of_mem I.endpoint hp)))
  have ann (i) (p : Space) (hp : p ∈ (G.surface.annulus i).support) : J.endpoint =ᶠ[𝓝[slab] p] I.endpoint := by
    apply germ (fun _ h ↦ G.surface.in_slab _ (G.surface.annulus_subset i h))
      (fun _ h ↦ H.surface.in_slab _ (H.surface.annulus_subset (m.annuli i) h)) _ _
      (I.image_support_of_oriented (ga i) (hA _) (m.annulus_surface i)) p hp
    · intro x hx
      exact le_of_not_gt fun near ↦ (ca x (G.surface.in_slab _ (G.surface.annulus_subset _ hx)) near).2.1 i hx
    · intro x hx
      exact le_of_not_gt fun near ↦ (cb x (H.surface.in_slab _ (H.surface.annulus_subset _ hx)) near).2.1 _ hx
  have cou (i) (p : Space) (hp : p ∈ (G.surface.coupon i).support) : J.endpoint =ᶠ[𝓝[slab] p] I.endpoint := by
    apply germ (fun _ h ↦ G.surface.in_slab _ (G.surface.coupon_subset i h))
      (fun _ h ↦ H.surface.in_slab _ (H.surface.coupon_subset (m.coupons i) h)) _ _
      (I.image_support_of_oriented (gq i) (hQ _) (m.coupon_surface i)) p hp
    · intro x hx
      exact le_of_not_gt fun near ↦ (ca x (G.surface.in_slab _ (G.surface.coupon_subset _ hx)) near).2.2 i hx
    · intro x hx
      exact le_of_not_gt fun near ↦ (cb x (H.surface.in_slab _ (H.surface.coupon_subset _ hx)) near).2.2 _ hx
  have images (P : SmoothPatch) (hs : P.support ⊆ slab) (he : ∀ p ∈ P.support, J.endpoint =ᶠ[𝓝[slab] p] I.endpoint) :
      J.tangentEndpoint '' P.orientedSupport = I.tangentEndpoint '' P.orientedSupport ∧
      ∀ S ⊆ P.support, J.endpoint '' S = I.endpoint '' S := by
    constructor
    · apply image_congr
      rintro ⟨p,v⟩ hp
      have mem := P.fst_mem_of_mem_orientedSupport hp
      exact AmbientIsotopy.tangentEndpoint_eq_of_eventuallyEq (hs mem) (he p mem) v
    · exact fun _ inc ↦ image_congr fun p hp ↦ (he p (inc hp)).eq_of_nhdsWithin (hs (inc hp))
  have ac (i) := images _ (fun _ hh ↦ G.surface.in_slab _ (G.surface.annulus_subset i hh)) (ann i)
  have cc (i) := images _ (fun _ hh ↦ G.surface.in_slab _ (G.surface.coupon_subset i hh)) (cou i)
  have att (i f) : (G.surface.attachmentImages i f).map (J.endpoint '' ·) = H.surface.attachmentImages (m.coupons i) f := by
    rw [← m.coupon_attachments]
    apply List.map_congr_left
    intro S hS
    apply (cc i).2
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hS
    rintro _ ⟨x,hx,rfl⟩
    exact (G.surface.coupon i).base_subset_support f ⟨x,⟨(G.surface.interval i f j).left_pos.le.trans hx.1,
      hx.2.trans (G.surface.interval i f j).right_lt_one.le⟩,rfl⟩
  refine ⟨J,I.flatAt_exterior e hd d1,⟨{
    bands := m.bands, annuli := m.annuli, coupons := m.coupons, band_color := m.band_color
    band_surface := bands, band_bases := fun i ↦ J.image_band_bases_of_support G H m.coupons att m.coupon_boundary i _
      (J.image_support_of_oriented (gb i) (hb' _) (bands i))
    annulus_surface := fun i ↦ (ac i).1.trans (m.annulus_surface i)
    annulus_direction := fun i ↦ ((ac i).2 _ ((G.surface.annulus i).base_subset_support _)).trans (m.annulus_direction i)
    annulus_color := m.annulus_color, coupon_surface := fun i ↦ (cc i).1.trans (m.coupon_surface i)
    coupon_bases := fun i f ↦ ((cc i).2 _ ((G.surface.coupon i).base_subset_support f)).trans (m.coupon_bases i f)
    coupon_attachments := att, coupon_boundary := m.coupon_boundary, coupon_color := m.coupon_color }⟩⟩

end Turaev94.RibbonGraphs

