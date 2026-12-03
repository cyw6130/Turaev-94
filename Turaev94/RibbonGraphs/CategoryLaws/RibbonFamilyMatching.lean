/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.RibbonFamilies
import Turaev94.RibbonGraphs.CategoryLaws.RibbonPorts
import Turaev94.RibbonGraphs.CategoryLaws.PortTransport
import Turaev94.RibbonGraphs.CategoryLaws.MatchingSupport

/-!
# Recovering labeled matchings from the oriented ribbon families

The geometric components give the indexing. Restricting the equality
of each colored family to one component recovers both its color and its
positive normal half-spaces. The port region distinguishes bands from annuli.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s : List (SignedColor C)} {G H : ColoredRibbonSurface C r s} {F : AmbientIsotopy}

/-- Matching of coupons and their ordered, colored attachment intervals. -/
structure CouponMatching (F : AmbientIsotopy) (G H : ColoredRibbonSurface C r s)
    (q : Fin G.surface.coupons ≃ Fin H.surface.coupons) : Prop where
  orientation : ∀ i, F.tangentEndpoint '' (G.surface.coupon i).orientedSupport = (H.surface.coupon (q i)).orientedSupport
  bases : ∀ i d, F.endpoint '' (G.surface.coupon i).base d = (H.surface.coupon (q i)).base d
  attachments : ∀ i d, (G.surface.attachmentImages i d).map (F.endpoint '' ·) = H.surface.attachmentImages (q i) d
  boundary : ∀ i d, G.surface.couponBoundary G.bandColor i d = H.surface.couponBoundary H.bandColor (q i) d
  color : ∀ i, HEq (G.couponColor i) (H.couponColor (q i))

private theorem component_orientation
    (ori : ∀ V, F.tangentEndpoint '' G.orientedRibbons V = H.orientedRibbons V)
    {i : RibbonIndex G.surface.toRibbonPieces} {j : RibbonIndex H.surface.toRibbonPieces}
    (support : F.endpoint '' (G.surface.ribbonPatch i).support = (H.surface.ribbonPatch j).support) :
    G.ribbonColor i = H.ribbonColor j ∧
    F.tangentEndpoint '' (G.surface.ribbonPatch i).orientedSupport = (H.surface.ribbonPatch j).orientedSupport := by
  have forward {p : Space × Space} (hp : p ∈ (G.surface.ribbonPatch i).orientedSupport) :
      G.ribbonColor i = H.ribbonColor j ∧ F.tangentEndpoint p ∈ (H.surface.ribbonPatch j).orientedSupport := by
    have hx := mem_image_of_mem F.tangentEndpoint (show p ∈ G.orientedRibbons (G.ribbonColor i) from ⟨i,rfl,hp⟩)
    rw [ori] at hx
    obtain ⟨k,hk,hy⟩ := hx
    have h : (F.tangentEndpoint p).1 ∈ (H.surface.ribbonPatch j).support :=
      support ▸ mem_image_of_mem F.endpoint ((G.surface.ribbonPatch i).fst_mem_of_mem_orientedSupport hp)
    cases H.surface.ribbonIndex_eq_of_mem ((H.surface.ribbonPatch k).fst_mem_of_mem_orientedSupport hy) h
    exact ⟨hk.symm,hy⟩
  obtain ⟨v,_,hb,ha,_⟩ := G.surface.orientation
  have orient : (G.surface.ribbonPatch i).positivelyOriented v := by cases i <;> first | apply hb | apply ha
  obtain ⟨p,hp⟩ := (G.surface.ribbonPatch i).isConnected_support.nonempty
  rw [← SmoothPatch.image_fst_orientedSupport _ orient] at hp
  obtain ⟨x,hx,_⟩ := hp
  have color := (forward hx).1
  refine ⟨color,Subset.antisymm (image_subset_iff.mpr (fun _ h ↦ (forward h).2)) ?_⟩
  intro p hp
  have mem : p ∈ H.orientedRibbons (H.ribbonColor j) := ⟨j,rfl,hp⟩
  rw [← ori] at mem
  obtain ⟨w,⟨k,_,hw⟩,rfl⟩ := mem
  have hy := (H.surface.ribbonPatch j).fst_mem_of_mem_orientedSupport hp
  rw [← support] at hy
  obtain ⟨z,hz,he⟩ := hy
  have hw' := (G.surface.ribbonPatch k).fst_mem_of_mem_orientedSupport hw
  have eq := F.leftInvOn_endpoint.injOn (G.surface.in_slab _ (G.surface.ribbonPatch_subset i hz))
    (G.surface.in_slab _ (G.surface.ribbonPatch_subset k hw')) he
  cases G.surface.ribbonIndex_eq_of_mem hw' (eq ▸ hz)
  exact mem_image_of_mem F.tangentEndpoint hw

private theorem component_side (side : F.endpoint '' G.surface.ribbonSides = H.surface.ribbonSides)
    {i : RibbonIndex G.surface.toRibbonPieces} {j : RibbonIndex H.surface.toRibbonPieces}
    (support : F.endpoint '' (G.surface.ribbonPatch i).support = (H.surface.ribbonPatch j).support) :
    F.endpoint '' G.surface.ribbonSide i = H.surface.ribbonSide j := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have h := mem_image_of_mem F.endpoint (show x ∈ G.surface.ribbonSides from mem_iUnion.mpr ⟨i,hx⟩)
    rw [side] at h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    have hy : F.endpoint x ∈ (H.surface.ribbonPatch j).support := support ▸ mem_image_of_mem _ (G.surface.ribbonSide_subset i hx)
    cases H.surface.ribbonIndex_eq_of_mem (H.surface.ribbonSide_subset k hk) hy
    exact hk
  · intro x hx
    have h : x ∈ H.surface.ribbonSides := mem_iUnion.mpr ⟨j,hx⟩
    rw [← side] at h
    obtain ⟨p,hp,rfl⟩ := h
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    have hy := H.surface.ribbonSide_subset j hx
    rw [← support] at hy
    obtain ⟨z,hz,he⟩ := hy
    have hp' := G.surface.ribbonSide_subset k hk
    have eq := F.leftInvOn_endpoint.injOn (G.surface.in_slab _ (G.surface.ribbonPatch_subset i hz))
      (G.surface.in_slab _ (G.surface.ribbonPatch_subset k hp')) he
    cases G.surface.ribbonIndex_eq_of_mem hp' (eq ▸ hz)
    exact mem_image_of_mem _ hk

/-- An endpoint matching all colored ribbon families, distinguished sides and coupons
matches the entire decorated graph. -/
theorem ambientIsotopic_of_ribbon_families
    (ori : ∀ V, F.tangentEndpoint '' G.orientedRibbons V = H.orientedRibbons V)
    (side : F.endpoint '' G.surface.ribbonSides = H.surface.ribbonSides)
    {q : Fin G.surface.coupons ≃ Fin H.surface.coupons} (h : CouponMatching F G H q) : AmbientIsotopic G H := by
  obtain ⟨e,he⟩ := AmbientIsotopy.exists_ribbonIndex_equiv (AmbientIsotopy.image_ribbonUnion ori)
  obtain ⟨_,_,_,_,gc,_⟩ := G.surface.orientation
  obtain ⟨_,_,_,_,hc,_⟩ := H.surface.orientation
  have typ (i) := F.ribbon_isLeft_iff G.surface H.surface q
    (fun j ↦ F.image_support_of_oriented (gc j) (hc _) (h.orientation j)) i (e i) (he i)
  let b := Equiv.sumIsLeft.symm.trans ((e.subtypeEquiv typ).trans Equiv.sumIsLeft)
  have right (i) : i.isRight ↔ (e i).isRight := by
    have h := typ i
    cases i <;> cases hi : e _ <;> simp_all
  let a := Equiv.sumIsRight.symm.trans ((e.subtypeEquiv right).trans Equiv.sumIsRight)
  have band (i : Fin G.surface.bands) : e (.inl i) = .inl (b i) := by
    have h := (typ (.inl i)).mp rfl
    change e (.inl i) = Sum.inl ((e (.inl i)).getLeft h)
    generalize he : e (.inl i) = j at h ⊢
    cases j with | inl => rfl | inr => cases h
  have ann (i : Fin G.surface.annuli) : e (.inr i) = .inr (a i) := by
    have h := (right (.inr i)).mp rfl
    change e (.inr i) = Sum.inr ((e (.inr i)).getRight h)
    generalize he : e (.inr i) = j at h ⊢
    cases j with | inr => rfl | inl => cases h
  have bs (i) := band i ▸ he (.inl i)
  have as' (i) := ann i ▸ he (.inr i)
  refine ⟨F,⟨{
    bands := b, annuli := a, coupons := q
    band_surface := fun i ↦ (component_orientation ori (bs i)).2
    band_color := fun i ↦ (component_orientation ori (bs i)).1
    band_bases := fun i ↦ F.image_band_bases_of_support G H q h.attachments h.boundary i _ (bs i)
    annulus_surface := fun i ↦ (component_orientation ori (as' i)).2
    annulus_color := fun i ↦ (component_orientation ori (as' i)).1
    annulus_direction := fun i ↦ component_side side (as' i)
    coupon_surface := h.orientation, coupon_bases := h.bases, coupon_attachments := h.attachments
    coupon_boundary := h.boundary, coupon_color := h.color }⟩⟩

end Turaev94.RibbonGraphs

