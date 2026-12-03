/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition
import Turaev94.RibbonGraphs.JuxtaposedSurface
import Turaev94.RibbonGraphs.CategoryProofs.LateralMatching
import Turaev94.RibbonGraphs.CategoryLaws.MatchingSupport
import Turaev94.RibbonGraphs.CategoryLaws.LateralTransport
import Turaev94.RibbonGraphs.CategoryLaws.TrackPlacement

/-!
# Horizontal juxtaposition descends to isotopy classes

Use shears that separate both complete isotopy tracks. Localizing each
conjugated motion away from the other track produces a single isotopy
for the union. Each ordered coupon and each directed piece follows its own
input motion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory MonoidalCategory
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u : List (SignedColor C)}
  {G G' : ColoredRibbonSurface C r s} {H H' : ColoredRibbonSurface C t u}
  {L N : ColoredRibbonSurface C (r ++ t) (s ++ u)}

/-- Any juxtaposed representatives of isotopic pairs give ambient-isotopic decorated unions. -/
theorem IsJuxtaposition.ambientIsotopic_of_ambientIsotopic
    (hL : IsJuxtaposition G H L) (hN : IsJuxtaposition G' H' N)
    (hG : AmbientIsotopic G G') (hH : AmbientIsotopic H H') : AmbientIsotopic L N := by
  obtain ⟨I,⟨g⟩⟩ := hG
  obtain ⟨J,⟨h⟩⟩ := hH
  obtain ⟨P,_,_,lo,hi⟩ := exists_track_placement G.surface H.surface I J
  have last (A : AmbientIsotopy) (S : Set Space) : A.endpoint '' S ⊆ A.track S := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(1,p),⟨⟨zero_le_one,le_rfl⟩,hp⟩,rfl⟩
  let Q : LateralPlacement G'.surface H'.surface := {
    leftShift := P.leftShift, rightShift := P.rightShift
    left_smooth := P.left_smooth, right_smooth := P.right_smooth, collars := P.collars
    left_side := fun p hp ↦ lo p (last I _ (g.image_support.symm ▸ hp))
    right_side := fun p hp ↦ hi p (last J _ (h.image_support.symm ▸ hp)) }
  let X := P.juxtaposition
  let Y := Q.juxtaposition
  have sep : Disjoint ((I.inShear P.left_smooth).track (lateralShift P.leftShift '' G.surface.support))
      ((J.inShear P.right_smooth).track (lateralShift P.rightShift '' H.surface.support)) := by
    rw [I.track_inShear,J.track_inShear,disjoint_left]
    rintro p ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hz := congrArg (fun p : Space ↦ p.2.2) he
    change y.2.2 = x.2.2 at hz
    have hr := hi y hy
    rw [he,hz] at hr
    exact (lo x hx).not_gt hr
  have hs : lateralShift P.rightShift '' H.surface.support ⊆ slab := by
    rintro _ ⟨p,hp,rfl⟩
    exact H.surface.in_slab p hp
  obtain ⟨M,ml,mr⟩ := AmbientIsotopy.exists_of_disjoint_tracks _ _
    (G.surface.isCompact.image (contDiff_lateralShift P.left_smooth).continuous)
    (H.surface.isCompact.image (contDiff_lateralShift P.right_smooth).continuous) hs sep
  have left (p : Space) (hp : p ∈ G.surface.support) := ml _ (mem_image_of_mem _ hp)
  have right (p : Space) (hp : p ∈ H.surface.support) := mr _ (mem_image_of_mem _ hp)
  let bands := X.bands.symm.trans ((g.bands.sumCongr h.bands).trans Y.bands)
  let annuli := X.annuli.symm.trans ((g.annuli.sumCongr h.annuli).trans Y.annuli)
  let coupons := X.coupons.symm.trans ((g.coupons.sumCongr h.coupons).trans Y.coupons)
  have band (i : Fin P.coloredSurface.surface.bands) :
      M.tangentEndpoint '' (P.coloredSurface.surface.band i).orientedSupport =
        (Q.coloredSurface.surface.band (bands i)).orientedSupport ∧
      (∃ e : Base ≃ Base, e (P.coloredSurface.surface.band i).start =
        (Q.coloredSurface.surface.band (bands i)).start ∧ ∀ d,
        M.endpoint '' (P.coloredSurface.surface.band i).base d = (Q.coloredSurface.surface.band (bands i)).base (e d)) ∧
      P.coloredSurface.bandColor i = Q.coloredSurface.bandColor (bands i) := by
    obtain ⟨(i|i),rfl⟩ := X.bands.surjective i <;> simp only [bands,Equiv.trans_apply,Equiv.symm_apply_apply]
    · exact X.left.transport_band Y.left g P.left_smooth left i
    · exact X.right.transport_band Y.right h P.right_smooth right i
  have annulus (i : Fin P.coloredSurface.surface.annuli) :
      M.tangentEndpoint '' (P.coloredSurface.surface.annulus i).orientedSupport =
        (Q.coloredSurface.surface.annulus (annuli i)).orientedSupport ∧
      M.endpoint '' (P.coloredSurface.surface.annulus i).directedBoundary =
        (Q.coloredSurface.surface.annulus (annuli i)).directedBoundary ∧
      P.coloredSurface.annulusColor i = Q.coloredSurface.annulusColor (annuli i) := by
    obtain ⟨(i|i),rfl⟩ := X.annuli.surjective i <;> simp only [annuli,Equiv.trans_apply,Equiv.symm_apply_apply]
    · exact X.left.transport_annulus Y.left g P.left_smooth left i
    · exact X.right.transport_annulus Y.right h P.right_smooth right i
  have coupon (i : Fin P.coloredSurface.surface.coupons) :
      M.tangentEndpoint '' (P.coloredSurface.surface.coupon i).orientedSupport =
        (Q.coloredSurface.surface.coupon (coupons i)).orientedSupport ∧
      (∀ e, M.endpoint '' (P.coloredSurface.surface.coupon i).base e =
        (Q.coloredSurface.surface.coupon (coupons i)).base e) ∧
      (∀ e, (P.coloredSurface.surface.attachmentImages i e).map (M.endpoint '' ·) =
        Q.coloredSurface.surface.attachmentImages (coupons i) e) ∧
      (∀ e, P.coloredSurface.surface.couponBoundary P.coloredSurface.bandColor i e =
        Q.coloredSurface.surface.couponBoundary Q.coloredSurface.bandColor (coupons i) e) ∧
      HEq (P.coloredSurface.couponColor i) (Q.coloredSurface.couponColor (coupons i)) := by
    have hc (j) : coupons (X.coupons j) = Y.coupons ((g.coupons.sumCongr h.coupons) j) := by
      simp only [coupons,Equiv.trans_apply,Equiv.symm_apply_apply]
    obtain ⟨(i|i),rfl⟩ := X.coupons.surjective i <;> rw [hc]
    · exact X.left.transport_coupon Y.left g P.left_smooth left i
    · exact X.right.transport_coupon Y.right h P.right_smooth right i
  obtain ⟨K⟩ := hL
  obtain ⟨S⟩ := hN
  apply ambientIsotopic_equivalence.trans (K.ambientIsotopic X)
  apply ambientIsotopic_equivalence.trans _ (Y.ambientIsotopic S)
  exact ⟨M,⟨{
    bands := bands, annuli := annuli, coupons := coupons
    band_surface := fun i ↦ (band i).1, band_bases := fun i ↦ (band i).2.1,
    band_color := fun i ↦ (band i).2.2
    annulus_surface := fun i ↦ (annulus i).1, annulus_direction := fun i ↦ (annulus i).2.1,
    annulus_color := fun i ↦ (annulus i).2.2
    coupon_surface := fun i ↦ (coupon i).1, coupon_bases := fun i ↦ (coupon i).2.1,
    coupon_attachments := fun i ↦ (coupon i).2.2.1, coupon_boundary := fun i ↦ (coupon i).2.2.2.1,
    coupon_color := fun i ↦ (coupon i).2.2.2.2 }⟩⟩

end Turaev94.RibbonGraphs

