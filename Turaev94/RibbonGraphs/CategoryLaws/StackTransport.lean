/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.CompressedTransport
public import Turaev94.RibbonGraphs.CategoryLaws.SeamTransport
import Turaev94.RibbonGraphs.CategoryLaws.PortTransport
import Turaev94.RibbonGraphs.CategoryLaws.MatchingSupport
public import Turaev94.RibbonGraphs.CategoryProofs.StackColors
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Decorated matching on the joined components of a stack

A motion that realizes the two compressed endpoints transports their
oriented pieces and coupon markings. Open components acquire their bases
from the external ports. Closed components retain the designated boundary.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
  {G G' : ColoredRibbonSurface C r s} {H H' : ColoredRibbonSurface C s t}
  {L L' : ColoredRibbonSurface C r t} {I J F : AmbientIsotopy}
  (m : ColoredMatching I G G') (n : ColoredMatching J H H')
  (lo : F.OnHalf I 0) (hi : F.OnHalf J (1/2))

private theorem joined_image {X : Type*} (f : X → X)
    (P : StackBand G.surface H.surface → Set X) (Q : StackBand G'.surface H'.surface → Set X)
    (h : ∀ b, f '' P b = Q ((m.bands.sumCongr n.bands) b)) (A : JoinedBand G.surface H.surface) :
    f '' (⋃ b : {b // joinedComponent G.surface H.surface b = A}, P b.val) =
      ⋃ b : {b // joinedComponent G'.surface H'.surface b = (m.joinedBandEquiv n) A}, Q b.val := by
  rw [image_iUnion]
  ext x
  simp only [mem_iUnion,h]
  constructor
  · rintro ⟨⟨b,hb⟩,hx⟩
    exact ⟨⟨_,congrArg (m.joinedBandEquiv n) hb⟩,hx⟩
  · rintro ⟨⟨b,hb⟩,hx⟩
    obtain ⟨b,rfl⟩ := (m.bands.sumCongr n.bands).surjective b
    exact ⟨⟨b,(m.joinedBandEquiv n).injective (a₁ := joinedComponent _ _ b) hb⟩,hx⟩

include lo hi in
theorem ColoredMatching.image_joinedOrientation (A : JoinedBand G.surface H.surface) :
    F.tangentEndpoint '' joinedOrientation G H A = joinedOrientation G' H' ((m.joinedBandEquiv n) A) := by
  refine joined_image m n F.tangentEndpoint
    (fun b ↦ compressTangent (stackBandData G H b).1 '' (stackBandData G H b).2.1.orientedSupport)
    (fun b ↦ compressTangent (stackBandData G' H' b).1 '' (stackBandData G' H' b).2.1.orientedSupport) ?_ A
  rintro (b|b)
  · exact (lo.oriented _ (fun _ h ↦ G.surface.in_slab _ (G.surface.band_subset b h))).trans
      (congrArg (compressTangent 0 '' ·) (m.band_surface b))
  · exact (hi.oriented _ (fun _ h ↦ H.surface.in_slab _ (H.surface.band_subset b h))).trans
      (congrArg (compressTangent (1/2) '' ·) (n.band_surface b))

theorem ColoredMatching.joinedColor_eq (A : JoinedBand G.surface H.surface) :
    A.color G H = ((m.joinedBandEquiv n) A).color G' H' := by
  induction A using Quotient.inductionOn with
  | _ a => cases a with
    | inl a => exact m.band_color a
    | inr a => exact n.band_color a

private theorem transported_annulus {r₁ s₁ : List (SignedColor C)} {U U' : ColoredRibbonSurface C r₁ s₁}
    {K : AmbientIsotopy} {a : ℝ} (h : F.OnHalf K a) (k : ColoredMatching K U U')
    (i : Fin U.surface.annuli) :
    F.tangentEndpoint '' (compressTangent a '' (U.surface.annulus i).orientedSupport) =
      compressTangent a '' (U'.surface.annulus (k.annuli i)).orientedSupport ∧
    F.endpoint '' (compressHeight a '' (U.surface.annulus i).directedBoundary) =
      compressHeight a '' (U'.surface.annulus (k.annuli i)).directedBoundary := by
  have hs (p : Space) (hp : p ∈ (U.surface.annulus i).support) := U.surface.in_slab p (U.surface.annulus_subset i hp)
  exact ⟨(h.oriented _ (fun _ hx ↦ hs _ hx)).trans (congrArg _ (k.annulus_surface i)),
    (h.image (fun _ hx ↦ hs _ ((U.surface.annulus i).base_subset_support _ hx))).trans
      (congrArg _ (k.annulus_direction i))⟩

include lo hi in
/-- Compare any two decorated stacks from a motion on the halves and the closed-chain boundaries. -/
theorem StackedRepresentative.ambientIsotopic_of_half_maps
    (P : StackedRepresentative G H L) (Q : StackedRepresentative G' H' L')
    (side : ∀ A : {A : JoinedBand G.surface H.surface // A.IsClosed _ _},
      F.endpoint '' joinedSide G H A.val = joinedSide G' H' ((m.joinedBandEquiv n) A.val)) :
    AmbientIsotopic L L' := by
  let e := m.joinedBandEquiv n
  let op : {A : JoinedBand G.surface H.surface // ¬A.IsClosed _ _} ≃ {A : JoinedBand G'.surface H'.surface // ¬A.IsClosed _ _} := e.subtypeEquiv (fun A ↦ (not_congr (m.isClosed_joinedBandEquiv_iff n A)).symm)
  let cl : {A : JoinedBand G.surface H.surface // A.IsClosed _ _} ≃ {A : JoinedBand G'.surface H'.surface // A.IsClosed _ _} := e.subtypeEquiv (fun A ↦ (m.isClosed_joinedBandEquiv_iff n A).symm)
  let b := P.bands.symm.trans (op.trans Q.bands)
  let a := P.annuli.symm.trans (((m.annuli.sumCongr n.annuli).sumCongr cl).trans Q.annuli)
  let q := P.coupons.symm.trans ((m.coupons.sumCongr n.coupons).trans Q.coupons)
  have oriented (i) : F.tangentEndpoint '' (L.surface.band i).orientedSupport =
      (L'.surface.band (b i)).orientedSupport := by
    obtain ⟨A,rfl⟩ := P.bands.surjective i
    simp only [b,Equiv.trans_apply,Equiv.symm_apply_apply,P.band_orientation,Q.band_orientation]
    exact m.image_joinedOrientation n lo hi A.val
  have bandCol (i) : L.bandColor i = L'.bandColor (b i) := by
    obtain ⟨A,rfl⟩ := P.bands.surjective i
    simp only [b,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact ((JoinedBand.carriesColor_iff ..).mp (P.band_color A)).symm.trans
      ((m.joinedColor_eq n A.val).trans ((JoinedBand.carriesColor_iff ..).mp (Q.band_color (op A))))
  have anns (i) : F.tangentEndpoint '' (L.surface.annulus i).orientedSupport = (L'.surface.annulus (a i)).orientedSupport ∧
      F.endpoint '' (L.surface.annulus i).directedBoundary = (L'.surface.annulus (a i)).directedBoundary ∧
      L.annulusColor i = L'.annulusColor (a i) := by
    obtain ⟨((j|j)|j),rfl⟩ := P.annuli.surjective i <;>
      simp only [a,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr]
    · obtain ⟨o,d,c⟩ := P.lower_annulus j
      obtain ⟨o',d',c'⟩ := Q.lower_annulus (m.annuli j)
      rw [o,d,c,o',d',c']
      exact ⟨(transported_annulus lo m j).1,(transported_annulus lo m j).2,m.annulus_color j⟩
    · obtain ⟨o,d,c⟩ := P.upper_annulus j
      obtain ⟨o',d',c'⟩ := Q.upper_annulus (n.annuli j)
      rw [o,d,c,o',d',c']
      exact ⟨(transported_annulus hi n j).1,(transported_annulus hi n j).2,n.annulus_color j⟩
    · rw [P.joined_annulus_orientation,Q.joined_annulus_orientation,P.joined_annulus_direction,Q.joined_annulus_direction]
      exact ⟨m.image_joinedOrientation n lo hi j.val,side j,
        ((JoinedBand.carriesColor_iff ..).mp (P.joined_annulus_color j)).symm.trans
          ((m.joinedColor_eq n j.val).trans ((JoinedBand.carriesColor_iff ..).mp (Q.joined_annulus_color (cl j))))⟩
  have coupons (i) : F.tangentEndpoint '' (L.surface.coupon i).orientedSupport =
      (L'.surface.coupon (q i)).orientedSupport ∧
      (∀ d, F.endpoint '' (L.surface.coupon i).base d = (L'.surface.coupon (q i)).base d) ∧
      (∀ d, (L.surface.attachmentImages i d).map (F.endpoint '' ·) = L'.surface.attachmentImages (q i) d) ∧
      (∀ d, L.surface.couponBoundary L.bandColor i d = L'.surface.couponBoundary L'.bandColor (q i) d) ∧
      HEq (L.couponColor i) (L'.couponColor (q i)) := by
    obtain ⟨j|j,rfl⟩ := P.coupons.surjective i <;>
      dsimp only [q,Equiv.trans_apply] <;> rw [Equiv.symm_apply_apply]
    · exact lo.coupon m (P.lower_coupon j) (Q.lower_coupon _)
    · exact hi.coupon n (P.upper_coupon j) (Q.upper_coupon _)
  refine ⟨F,⟨{
    bands := b, annuli := a, coupons := q, band_surface := oriented, band_color := bandCol
    band_bases := fun i ↦ ?_
    annulus_surface := fun i ↦ (anns i).1, annulus_direction := fun i ↦ (anns i).2.1
    annulus_color := fun i ↦ (anns i).2.2
    coupon_surface := fun i ↦ (coupons i).1, coupon_bases := fun i ↦ (coupons i).2.1
    coupon_attachments := fun i ↦ (coupons i).2.2.1, coupon_boundary := fun i ↦ (coupons i).2.2.2.1
    coupon_color := fun i ↦ (coupons i).2.2.2.2 }⟩⟩
  apply F.image_band_bases_of_support L L' q (fun i ↦ (coupons i).2.2.1) (fun i ↦ (coupons i).2.2.2.1)
  obtain ⟨_,_,v,_⟩ := L.surface.orientation
  obtain ⟨_,_,w,_⟩ := L'.surface.orientation
  exact F.image_support_of_oriented (v i) (w _) (oriented i)

end Turaev94.RibbonGraphs

