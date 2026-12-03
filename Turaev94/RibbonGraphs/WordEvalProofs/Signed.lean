/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations

/-!
# The two choices of braiding and twist

A negative crossing uses the reverse braiding. Its balancing is the mirror twist
of I.1.4, so the two hexagons and the balancing equation apply to either sign.
-/

@[expose] public section

namespace Turaev94.WordEvalProofs

open CategoryTheory MonoidalCategory BraidedCategory TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding used when crossing blocks with the given sign. -/
abbrev signedBraiding (sign : CrossingSign) : BraidedCategory C :=
  match sign with
  | .pos => inferInstance
  | .neg => reverseBraiding C

/-- The crossing between the evaluated objects of two blocks. -/
abbrev braid (sign : CrossingSign) (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  @BraidedCategory.braiding C _ _ (signedBraiding sign) X Y

variable [BalancedCategory C]

/-- The natural twist automorphism for a positive or negative full turn. -/
abbrev turn (sign : CrossingSign) : 𝟭 C ≅ 𝟭 C :=
  match sign with
  | .pos => BalancedCategory.twist
  | .neg => BalancedCategory.twist.symm

/-- Balancing expresses either signed turn on a tensor product as two turns and two crossings. -/
theorem turn_tensor (sign : CrossingSign) (X Y : C) :
    (turn sign).hom.app (X ⊗ Y) =
      ((turn sign).hom.app X ⊗ₘ (turn sign).hom.app Y) ≫
        (braid sign X Y).hom ≫ (braid sign Y X).hom := by
  cases sign with
  | pos => exact BalancedCategory.twist_tensor X Y
  | neg => exact @BalancedCategory.twist_tensor C _ _ (reverseBraiding C) (mirrorBalanced C) X Y

end Turaev94.WordEvalProofs
