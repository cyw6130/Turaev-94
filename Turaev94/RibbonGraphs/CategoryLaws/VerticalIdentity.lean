/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.IdentityMatching

/-!
# Decorated vertical identity laws

The indexed component of each original band contains its incident identity
strips. There are no closed joined components. Every old annulus and coupon
therefore matches its unique copy in the compressed half.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s : List (SignedColor C)} {G L : ColoredRibbonSurface C r s}

/-- Inserting the identity below a decorated graph preserves its ambient isotopy class. -/
theorem StackedRepresentative.ambientIsotopic_vertical_lower
    (K : StackedRepresentative (verticalTangle r).val G L) :
    AmbientIsotopic G L := by
  let dir (i : Fin r.length) := strandStart r[i]
  let V := (verticalTangle r).val
  let components := G.surface.lowerIdentityComponentEquiv dir
  have openComponent := G.surface.not_isClosed_lower_identity dir
  let closed := {A : JoinedBand V.surface G.surface // A.IsClosed V.surface G.surface}
  let empty : IsEmpty closed := ⟨fun A ↦ openComponent A.val A.property⟩
  let index := components.symm.trans (Equiv.subtypeUnivEquiv openComponent).symm
  let old (α : Type) := (Equiv.emptySum (Fin 0) α).symm
  let annuli := (old (Fin G.surface.annuli)).trans ((Equiv.sumEmpty _ closed).symm.trans K.annuli)
  apply ambientIsotopic_of_vertical_extension .bottom (index.trans K.bands) annuli
    ((old (Fin G.surface.coupons)).trans K.coupons)
  · intro b
    exact (K.band_orientation (index b)).trans (joinedOrientation_lower_identity G b)
  · intro b
    exact K.band_color (index b) (.inr b) rfl
  · intro a
    exact K.upper_annulus a
  · intro q
    exact K.upper_coupon q

/-- Inserting the identity above a decorated graph preserves its ambient isotopy class. -/
theorem StackedRepresentative.ambientIsotopic_vertical_upper
    (K : StackedRepresentative G (verticalTangle s).val L) :
    AmbientIsotopic G L := by
  let dir (i : Fin s.length) := strandStart s[i]
  let V := (verticalTangle s).val
  let components := G.surface.upperIdentityComponentEquiv dir
  have openComponent := G.surface.not_isClosed_upper_identity dir
  let closed := {A : JoinedBand G.surface V.surface // A.IsClosed G.surface V.surface}
  let empty : IsEmpty closed := ⟨fun A ↦ openComponent A.val A.property⟩
  let index := components.symm.trans (Equiv.subtypeUnivEquiv openComponent).symm
  let old (α : Type) := (Equiv.sumEmpty α (Fin 0)).symm
  let annuli := (old (Fin G.surface.annuli)).trans ((Equiv.sumEmpty _ closed).symm.trans K.annuli)
  apply ambientIsotopic_of_vertical_extension .top (index.trans K.bands) annuli
    ((old (Fin G.surface.coupons)).trans K.coupons)
  · intro b
    exact (K.band_orientation (index b)).trans (joinedOrientation_upper_identity G b)
  · intro b
    exact K.band_color (index b) (.inl b) rfl
  · intro a
    exact K.lower_annulus a
  · intro q
    exact K.lower_coupon q

end Turaev94.RibbonGraphs

