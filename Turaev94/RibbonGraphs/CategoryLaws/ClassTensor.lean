/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.JuxtapositionDescent
public import Turaev94.RibbonGraphs.JuxtaposedSurface
import Turaev94.RibbonGraphs.CategoryProofs.LateralMatching

/-!
# Horizontal tensor of graph and tangle classes

The two quotient operations are induced by the same placement on the colored
representatives. Forgetting the coupon-free condition commutes with tensor.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u : List (SignedColor C)}

/-- Horizontal juxtaposition of isotopy classes. -/
noncomputable def RibbonGraphHom.juxtapose (g : RibbonGraphHom C r s) (h : RibbonGraphHom C t u) :
    RibbonGraphHom C (r ++ t) (s ++ u) :=
  Quotient.map₂ ColoredRibbonSurface.juxtapose (fun G G' hG H H' hH ↦
    (G.isJuxtaposition_juxtapose H).ambientIsotopic_of_ambientIsotopic
      (G'.isJuxtaposition_juxtapose H') hG hH) g h

/-- Any juxtaposition computes the horizontal tensor on the quotient. -/
theorem IsJuxtaposition.isotopyClass_eq_juxtapose {G : ColoredRibbonSurface C r s}
    {H : ColoredRibbonSurface C t u} {L : ColoredRibbonSurface C (r ++ t) (s ++ u)}
    (h : IsJuxtaposition G H L) : L.isotopyClass = G.isotopyClass.juxtapose H.isotopyClass :=
  h.isotopyClass_eq (G.isJuxtaposition_juxtapose H)

/-- Horizontal juxtaposition on the coupon-free quotient. -/
noncomputable def RibbonTangleHom.juxtapose (g : RibbonTangleHom C r s) (h : RibbonTangleHom C t u) :
    RibbonTangleHom C (r ++ t) (s ++ u) :=
  Quotient.map₂ ColoredRibbonTangle.juxtapose (fun G G' hG H H' hH ↦
    (G.val.isJuxtaposition_juxtapose H.val).ambientIsotopic_of_ambientIsotopic
      (G'.val.isJuxtaposition_juxtapose H'.val) hG hH) g h

theorem RibbonTangleHom.toRibbonGraphHom_juxtapose (g : RibbonTangleHom C r s) (h : RibbonTangleHom C t u) :
    (g.juxtapose h).toRibbonGraphHom = g.toRibbonGraphHom.juxtapose h.toRibbonGraphHom :=
  Quotient.inductionOn₂ g h (fun _ _ ↦ rfl)

end Turaev94.RibbonGraphs

