/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
import Turaev94.RibbonGraphs.CategoryProofs.PortMatching
import Turaev94.RibbonGraphs.CategoryProofs.StackColors

/-!
# Uniqueness of a stacked representative

Two presentations of the same decorated stack have the same oriented
pieces after renumbering. Matching their free and attached bases gives
a color-preserving matching for the stationary ambient isotopy.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

private theorem image_fst_orientedSupport (P : SmoothPatch) {v : Space → Space}
    (hv : P.positivelyOriented v) : Prod.fst '' P.orientedSupport = P.support := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, he, _⟩, rfl⟩
    exact ⟨p, hp, he⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(P.param p, v (P.param p)), ⟨p, hp, rfl, hv p hp⟩, rfl⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
  {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
  {L M : ColoredRibbonSurface C r t}

namespace StackedRepresentative

variable (K : StackedRepresentative G H L) (J : StackedRepresentative G H M)

private theorem coupon_eq (q : Fin L.surface.coupons) :
    let j := J.coupons (K.coupons.symm q)
    (L.surface.coupon q).orientedSupport = (M.surface.coupon j).orientedSupport ∧
    (∀ e, (L.surface.coupon q).base e = (M.surface.coupon j).base e) ∧
    (∀ e, L.surface.attachmentImages q e = M.surface.attachmentImages j e) ∧
    (∀ e, L.surface.couponBoundary L.bandColor q e = M.surface.couponBoundary M.bandColor j e) ∧
    HEq (L.couponColor q) (M.couponColor j) := by
  obtain ⟨q, rfl⟩ := K.coupons.surjective q
  dsimp only
  rw [Equiv.symm_apply_apply]
  have compare {a : ℝ} {r' t' : List (SignedColor C)} {N : ColoredRibbonSurface C r' t'}
      {q : Fin N.surface.coupons} {i : Fin L.surface.coupons} {j : Fin M.surface.coupons}
      (h : CompressedCoupon N L a q i) (h' : CompressedCoupon N M a q j) :=
    And.intro (h.orientation.symm.trans h'.orientation) <|
    And.intro (fun e ↦ (h.bases e).symm.trans (h'.bases e)) <|
    And.intro (fun e ↦ (h.attachments e).symm.trans (h'.attachments e)) <|
    And.intro (fun e ↦ (h.boundary e).symm.trans (h'.boundary e))
      (h.color.symm.trans h'.color)
  cases q with
  | inl q => exact compare (K.lower_coupon q) (J.lower_coupon q)
  | inr q => exact compare (K.upper_coupon q) (J.upper_coupon q)

private theorem annulus_eq (a : Fin L.surface.annuli) :
    let j := J.annuli (K.annuli.symm a)
    (L.surface.annulus a).orientedSupport = (M.surface.annulus j).orientedSupport ∧
    (L.surface.annulus a).directedBoundary = (M.surface.annulus j).directedBoundary ∧
    L.annulusColor a = M.annulusColor j := by
  obtain ⟨(i | A), rfl⟩ := K.annuli.surjective a
  · cases i with
    | inl i =>
      simp only [Equiv.symm_apply_apply]
      obtain ⟨h₁, h₂, h₃⟩ := K.lower_annulus i
      obtain ⟨j₁, j₂, j₃⟩ := J.lower_annulus i
      exact ⟨h₁.trans j₁.symm, h₂.trans j₂.symm, h₃.trans j₃.symm⟩
    | inr i =>
      simp only [Equiv.symm_apply_apply]
      obtain ⟨h₁, h₂, h₃⟩ := K.upper_annulus i
      obtain ⟨j₁, j₂, j₃⟩ := J.upper_annulus i
      exact ⟨h₁.trans j₁.symm, h₂.trans j₂.symm, h₃.trans j₃.symm⟩
  · simp only [Equiv.symm_apply_apply]
    exact ⟨(K.joined_annulus_orientation A).trans (J.joined_annulus_orientation A).symm,
      (K.joined_annulus_direction A).trans (J.joined_annulus_direction A).symm,
      ((JoinedBand.carriesColor_iff G H A.val _).mp (K.joined_annulus_color A)).symm.trans
        ((JoinedBand.carriesColor_iff G H A.val _).mp (J.joined_annulus_color A))⟩

include K J in
/-- The stationary isotopy identifies all markings of two presentations of a fixed stack. -/
theorem ambientIsotopic : AmbientIsotopic L M := by
  refine ⟨AmbientIsotopy.refl, ⟨?_⟩⟩
  let cb := K.bands.symm.trans J.bands
  let cq := K.coupons.symm.trans J.coupons
  have oriented (b : Fin L.surface.bands) :
      (L.surface.band b).orientedSupport = (M.surface.band (cb b)).orientedSupport := by
    obtain ⟨A,rfl⟩ := K.bands.surjective b
    simp only [cb, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (K.band_orientation A).trans (J.band_orientation A).symm
  refine {
    bands := cb, annuli := K.annuli.symm.trans J.annuli, coupons := cq
    band_surface := fun b ↦ ?_
    band_bases := fun b ↦ ?_
    band_color := fun b ↦ ?_
    annulus_surface := fun a ↦ ?_
    annulus_direction := fun a ↦ ?_
    annulus_color := fun a ↦ (K.annulus_eq J a).2.2
    coupon_surface := fun q ↦ ?_
    coupon_bases := fun q e ↦ ?_
    coupon_attachments := fun q e ↦ ?_
    coupon_boundary := fun q ↦ (K.coupon_eq J q).2.2.2.1
    coupon_color := fun q ↦ (K.coupon_eq J q).2.2.2.2 }
  · rw [AmbientIsotopy.tangentEndpoint_refl, image_id]
    exact oriented b
  · obtain ⟨v, _, hv, _⟩ := L.surface.orientation
    obtain ⟨w, _, hw, _⟩ := M.surface.orientation
    have hs := congrArg (Prod.fst '' ·) (oriented b)
    rw [image_fst_orientedSupport _ (hv b), image_fst_orientedSupport _ (hw (cb b))] at hs
    obtain ⟨e, he, hb⟩ := band_bases_eq_of_support_eq L M cq
      (fun q ↦ (K.coupon_eq J q).2.2.1) (fun q ↦ (K.coupon_eq J q).2.2.2.1) b (cb b) hs
    exact ⟨e, he, fun d ↦ (image_id' _).trans (hb d)⟩
  · obtain ⟨A,rfl⟩ := K.bands.surjective b
    simp only [cb, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ((JoinedBand.carriesColor_iff G H A.val _).mp (K.band_color A)).symm.trans
      ((JoinedBand.carriesColor_iff G H A.val _).mp (J.band_color A))
  · rw [AmbientIsotopy.tangentEndpoint_refl, image_id]
    exact (K.annulus_eq J a).1
  · exact (image_id' _).trans (K.annulus_eq J a).2.1
  · rw [AmbientIsotopy.tangentEndpoint_refl, image_id]
    exact (K.coupon_eq J q).1
  · exact (image_id' _).trans ((K.coupon_eq J q).2.1 e)
  · change List.map (fun S ↦ id '' S) _ = _
    rw [show (fun S : Set Space ↦ id '' S) = id from funext image_id', List.map_id]
    exact (K.coupon_eq J q).2.2.1 e

include K J in
theorem isotopyClass_eq : L.isotopyClass = M.isotopyClass :=
  (K.ambientIsotopic J).isotopyClass_eq

end StackedRepresentative

end Turaev94.RibbonGraphs
