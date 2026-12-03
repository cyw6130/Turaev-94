/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Juxtaposition of embedded colored ribbon surfaces

Concatenate the signed exterior words while preserving each ordered coupon boundary
and its color. Every pair of smooth, embedded colored ribbon surfaces admits the
specified geometric tensor representative of Turaev I.2.3.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

noncomputable section

namespace RibbonSurface

/-- Transport boundary lengths while retaining all embedded pieces and all coupon indices. -/
def reindexBoundary (G : RibbonSurface k l) {r t : ℕ} (hr : k = r) (ht : l = t) : RibbonSurface r t where
  toRibbonPieces := G.toRibbonPieces
  arity := G.arity
  ends := G.ends.trans (by subst r; subst t; exact Equiv.refl _)
  interval := G.interval
  ordered := G.ordered
  base_eq := by subst r; subst t; exact G.base_eq
  disjoint_bands := G.disjoint_bands
  disjoint_annuli := G.disjoint_annuli
  disjoint_coupons := G.disjoint_coupons
  band_annulus := G.band_annulus
  coupon_annulus := G.coupon_annulus
  band_coupon := by subst r; subst t; exact G.band_coupon
  in_slab := G.in_slab
  smooth_seams := G.smooth_seams
  orientation := G.orientation
  collars := by subst r; subst t; exact G.collars

theorem reindex_signed_input (G : RibbonSurface k l) {r t : ℕ} (hr : k = r) (ht : l = t)
    (c : Fin G.bands → C) (i : Fin k) :
    (G.reindexBoundary hr ht).signedColor c (.input (i.cast hr)) = G.signedColor c (.input i) := by
  subst r; subst t; rfl

theorem reindex_signed_output (G : RibbonSurface k l) {r t : ℕ} (hr : k = r) (ht : l = t)
    (c : Fin G.bands → C) (i : Fin l) :
    (G.reindexBoundary hr ht).signedColor c (.output (i.cast ht)) = G.signedColor c (.output i) := by
  subst r; subst t; rfl

theorem reindex_couponBoundary (G : RibbonSurface k l) {r t : ℕ} (hr : k = r) (ht : l = t)
    (c : Fin G.bands → C) (q : Fin G.coupons) (e : Base) :
    (G.reindexBoundary hr ht).couponBoundary c q e = G.couponBoundary c q e := by
  subst r; subst t; rfl

end RibbonSurface

namespace LateralPlacement

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t u v : List (SignedColor C)}
variable {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
variable (P : LateralPlacement G.surface H.surface)

/-- The two original color assignments on the concatenated list of bands. -/
def combinedBandColor (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C u v) :
    Fin (G.surface.bands+H.surface.bands) → C := Fin.addCases G.bandColor H.bandColor

theorem leftPort_preimage (I : Port s.length t.length G.surface.coupons G.surface.arity) :
    (combinedEnds G.surface H.surface).symm (leftPort G.surface H.surface I) =
      ((G.surface.ends.symm I).1.castAdd H.surface.bands,(G.surface.ends.symm I).2) := by
  apply (combinedEnds G.surface H.surface).injective
  rw [Equiv.apply_symm_apply,combinedEnds_left,Prod.mk.eta,Equiv.apply_symm_apply]

theorem rightPort_preimage (I : Port u.length v.length H.surface.coupons H.surface.arity) :
    (combinedEnds G.surface H.surface).symm (rightPort G.surface H.surface I) =
      (Fin.natAdd G.surface.bands (H.surface.ends.symm I).1,(H.surface.ends.symm I).2) := by
  apply (combinedEnds G.surface H.surface).injective
  rw [Equiv.apply_symm_apply,combinedEnds_right,Prod.mk.eta,Equiv.apply_symm_apply]

theorem signed_left (I : Port s.length t.length G.surface.coupons G.surface.arity) :
    P.surface.signedColor (combinedBandColor G H) (leftPort G.surface H.surface I) =
      G.surface.signedColor G.bandColor I := by
  have he : P.surface.ends.symm (leftPort G.surface H.surface I) =
      ((G.surface.ends.symm I).1.castAdd H.surface.bands,(G.surface.ends.symm I).2) := leftPort_preimage I
  unfold RibbonSurface.signedColor
  rw [he]
  simp only [surface,combinedPieces,Fin.addCases_left,Band.shear,combinedBandColor]
  cases I with
  | input _ | output _ => rfl
  | coupon _ e _ => cases e <;> rfl

theorem signed_right (I : Port u.length v.length H.surface.coupons H.surface.arity) :
    P.surface.signedColor (combinedBandColor G H) (rightPort G.surface H.surface I) =
      H.surface.signedColor H.bandColor I := by
  have he : P.surface.ends.symm (rightPort G.surface H.surface I) =
      (Fin.natAdd G.surface.bands (H.surface.ends.symm I).1,(H.surface.ends.symm I).2) := rightPort_preimage I
  unfold RibbonSurface.signedColor
  rw [he]
  simp only [surface,combinedPieces,Fin.addCases_right,Band.shear,combinedBandColor]
  cases I with
  | input _ | output _ => rfl
  | coupon _ e _ => cases e <;> rfl

/-- The concatenated boundary length casts keep every patch and color index unchanged. -/
def coloredBase : RibbonSurface (s++u).length (t++v).length :=
  P.surface.reindexBoundary (List.length_append (as := s) (bs := u)).symm (List.length_append (as := t) (bs := v)).symm

theorem combined_input (i : Fin (s++u).length) :
    P.coloredBase.signedColor (combinedBandColor G H) (.input i) = (s++u)[i] := by
  obtain ⟨i,rfl⟩ := (finCongr (List.length_append (as := s) (bs := u)).symm).surjective i
  apply (P.surface.reindex_signed_input (List.length_append (as := s) (bs := u)).symm (List.length_append (as := t) (bs := v)).symm (combinedBandColor G H) i).trans
  induction i using Fin.addCases with
  | left i =>
    apply (P.signed_left (.input i)).trans
    rw [G.input_colors]
    simp [List.getElem_append_left]
  | right i =>
    apply (P.signed_right (.input i)).trans
    rw [H.input_colors]
    simp [List.getElem_append_right]

theorem combined_output (i : Fin (t++v).length) :
    P.coloredBase.signedColor (combinedBandColor G H) (.output i) = (t++v)[i] := by
  obtain ⟨i,rfl⟩ := (finCongr (List.length_append (as := t) (bs := v)).symm).surjective i
  apply (P.surface.reindex_signed_output (List.length_append (as := s) (bs := u)).symm (List.length_append (as := t) (bs := v)).symm (combinedBandColor G H) i).trans
  induction i using Fin.addCases with
  | left i =>
    apply (P.signed_left (.output i)).trans
    rw [G.output_colors]
    simp [List.getElem_append_left]
  | right i =>
    apply (P.signed_right (.output i)).trans
    rw [H.output_colors]
    simp [List.getElem_append_right]

theorem left_boundary (q : Fin G.surface.coupons) (e : Base) :
    P.coloredBase.couponBoundary (combinedBandColor G H) (q.castAdd H.surface.coupons) e =
      G.surface.couponBoundary G.bandColor q e := by
  apply (P.surface.reindex_couponBoundary (List.length_append (as := s) (bs := u)).symm (List.length_append (as := t) (bs := v)).symm (combinedBandColor G H) _ e).trans
  apply List.ext_getElem
  · simp [RibbonSurface.couponBoundary,surface,combinedArity]
  · intro n h₁ h₂
    simp only [RibbonSurface.couponBoundary,List.getElem_ofFn]
    have hn : n < G.surface.arity q e := by simpa [RibbonSurface.couponBoundary] using h₂
    exact P.signed_left (.coupon q e ⟨n,hn⟩)

theorem right_boundary (q : Fin H.surface.coupons) (e : Base) :
    P.coloredBase.couponBoundary (combinedBandColor G H) (Fin.natAdd G.surface.coupons q) e =
      H.surface.couponBoundary H.bandColor q e := by
  apply (P.surface.reindex_couponBoundary (List.length_append (as := s) (bs := u)).symm (List.length_append (as := t) (bs := v)).symm (combinedBandColor G H) _ e).trans
  apply List.ext_getElem
  · simp [RibbonSurface.couponBoundary,surface,combinedArity]
  · intro n h₁ h₂
    simp only [RibbonSurface.couponBoundary,List.getElem_ofFn]
    have hn : n < H.surface.arity q e := by simpa [RibbonSurface.couponBoundary] using h₂
    exact P.signed_right (.coupon q e ⟨n,hn⟩)

/-- The hom type attached to a coupon after the two diagrams are juxtaposed. -/
abbrev couponHom (q : Fin (G.surface.coupons+H.surface.coupons)) :=
  boundaryObject (P.coloredBase.couponBoundary (combinedBandColor G H) q .bottom) ⟶
    boundaryObject (P.coloredBase.couponBoundary (combinedBandColor G H) q .top)

theorem left_couponHom (q : Fin G.surface.coupons) : P.couponHom (q.castAdd H.surface.coupons) =
    (boundaryObject (G.surface.couponBoundary G.bandColor q .bottom) ⟶
      boundaryObject (G.surface.couponBoundary G.bandColor q .top)) := by rw [couponHom,P.left_boundary,P.left_boundary]

theorem right_couponHom (q : Fin H.surface.coupons) : P.couponHom (Fin.natAdd G.surface.coupons q) =
    (boundaryObject (H.surface.couponBoundary H.bandColor q .bottom) ⟶
      boundaryObject (H.surface.couponBoundary H.bandColor q .top)) := by rw [couponHom,P.right_boundary,P.right_boundary]

/-- The embedded colored juxtaposition on its entire pair of signed boundaries. -/
def coloredSurface : ColoredRibbonSurface C (s++u) (t++v) where
  surface := P.coloredBase
  bandColor := combinedBandColor G H
  annulusColor := Fin.addCases G.annulusColor H.annulusColor
  input_colors := P.combined_input
  output_colors := P.combined_output
  couponColor := Fin.addCases (motive := P.couponHom)
    (fun q ↦ cast (P.left_couponHom q).symm (G.couponColor q))
    (fun q ↦ cast (P.right_couponHom q).symm (H.couponColor q))


theorem left_attachments (q : Fin G.surface.coupons) (e : Base) :
    (G.surface.attachmentImages q e).map (lateralShift P.leftShift '' ·) =
      P.coloredBase.attachmentImages (q.castAdd H.surface.coupons) e := by
  apply List.ext_getElem
  · simp [RibbonSurface.attachmentImages,coloredBase,RibbonSurface.reindexBoundary,surface,combinedArity]
  · intro n hn hm
    simp only [RibbonSurface.attachmentImages,List.getElem_map,List.getElem_ofFn]
    simp only [coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,combinedInterval,
      Fin.addCases_left,Coupon.shear,Rectangle.shear,SmoothPatch.shear,Function.comp_apply]
    exact image_image (lateralShift P.leftShift) (fun t ↦ (G.surface.coupon q).param (t,e.coordinate)) _

theorem right_attachments (q : Fin H.surface.coupons) (e : Base) :
    (H.surface.attachmentImages q e).map (lateralShift P.rightShift '' ·) =
      P.coloredBase.attachmentImages (Fin.natAdd G.surface.coupons q) e := by
  apply List.ext_getElem
  · simp [RibbonSurface.attachmentImages,coloredBase,RibbonSurface.reindexBoundary,surface,combinedArity]
  · intro n hn hm
    simp only [RibbonSurface.attachmentImages,List.getElem_map,List.getElem_ofFn]
    simp only [coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,combinedInterval,
      Fin.addCases_right,Coupon.shear,Rectangle.shear,SmoothPatch.shear,Function.comp_apply]
    exact image_image (lateralShift P.rightShift) (fun t ↦ (H.surface.coupon q).param (t,e.coordinate)) _

theorem leftInclusion : LateralInclusion G P.coloredSurface P.leftShift
    (fun i ↦ i.castAdd H.surface.bands) (fun i ↦ i.castAdd H.surface.annuli) (fun i ↦ i.castAdd H.surface.coupons) :=
  { band := fun b p _ ↦ by
      simp only [Function.comp_apply,coloredSurface,coloredBase,
        RibbonSurface.reindexBoundary,surface,combinedPieces,Fin.addCases_left,Band.shear,Rectangle.shear,SmoothPatch.shear]
    start := fun b ↦ by
      simp only [coloredSurface,coloredBase,
        RibbonSurface.reindexBoundary,surface,combinedPieces,Fin.addCases_left,Band.shear]
    band_color := fun b ↦ by simp [coloredSurface,combinedBandColor]
    annulus := fun a p _ ↦ by
      simp [coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,Annulus.shear,SmoothPatch.shear]
    direction := fun a ↦ by
      simp [coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,Annulus.shear]
    annulus_color := fun a ↦ by simp [coloredSurface]
    coupon := fun q p _ ↦ by
      simp [coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,Coupon.shear,Rectangle.shear,SmoothPatch.shear]
    attachments := fun q e ↦ P.left_attachments q e
    boundary := fun q e ↦ (P.left_boundary q e).symm
    color := fun q ↦ by
      simp only [coloredSurface,Fin.addCases_left]
      exact (cast_heq ..).symm }

theorem rightInclusion : LateralInclusion H P.coloredSurface P.rightShift
    (Fin.natAdd G.surface.bands) (Fin.natAdd G.surface.annuli) (Fin.natAdd G.surface.coupons) :=
  { band := fun b p _ ↦ by
      simp [coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,Band.shear,Rectangle.shear,SmoothPatch.shear]
    start := fun b ↦ by
      simp [coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,Band.shear]
    band_color := fun b ↦ by simp [coloredSurface,combinedBandColor]
    annulus := fun a p _ ↦ by
      simp [coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,Annulus.shear,SmoothPatch.shear]
    direction := fun a ↦ by
      simp [coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,Annulus.shear]
    annulus_color := fun a ↦ by simp [coloredSurface]
    coupon := fun q p _ ↦ by
      simp [coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,Coupon.shear,Rectangle.shear,SmoothPatch.shear]
    attachments := fun q e ↦ P.right_attachments q e
    boundary := fun q e ↦ (P.right_boundary q e).symm
    color := fun q ↦ by
      simp only [coloredSurface,Fin.addCases_right]
      exact (cast_heq ..).symm }

/-- The constructed graph realizes the geometrically characterized juxtaposition. -/
def juxtaposition : Juxtaposition G H P.coloredSurface where
  placement := P
  support_eq := P.combinedPieces_support
  bands := finSumFinEquiv
  annuli := finSumFinEquiv
  coupons := finSumFinEquiv
  left := P.leftInclusion
  right := P.rightInclusion

end LateralPlacement

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t u v : List (SignedColor C)}

/-- Horizontal tensor on geometric presentations, using a smooth separating placement. -/
def ColoredRibbonSurface.juxtapose (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C u v) :
    ColoredRibbonSurface C (s++u) (t++v) :=
  (Classical.choice (LateralPlacement.nonempty G.surface H.surface)).coloredSurface

theorem ColoredRibbonSurface.isJuxtaposition_juxtapose (G : ColoredRibbonSurface C s t)
    (H : ColoredRibbonSurface C u v) : IsJuxtaposition G H (G.juxtapose H) :=
  ⟨(Classical.choice (LateralPlacement.nonempty G.surface H.surface)).juxtaposition⟩

/-- The same operation on coupon-free representatives of the ribbon tangle subcategory. -/
def ColoredRibbonTangle.juxtapose (G : ColoredRibbonTangle C s t) (H : ColoredRibbonTangle C u v) :
    ColoredRibbonTangle C (s++u) (t++v) := by
  refine ⟨G.val.juxtapose H.val, ?_⟩
  change G.val.surface.coupons + H.val.surface.coupons = 0
  rw [G.property,H.property,Nat.zero_add]

/-- Every pair of colored ribbon graphs has an embedded representative of its juxtaposition. -/
theorem exists_juxtaposition {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C u v) :
    ∃ J : ColoredRibbonSurface C (s++u) (t++v), IsJuxtaposition G H J := by
  obtain ⟨P⟩ := LateralPlacement.nonempty G.surface H.surface
  exact ⟨P.coloredSurface,⟨P.juxtaposition⟩⟩


end

end Turaev94.RibbonGraphs
