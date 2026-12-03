/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
/-!
# Bent crossings and the double curl

The cup slides past a crossing by the hexagon and naturality. Applying the same
identity in the reverse braiding gives the other sign in I.(3.2.g).
-/

@[expose] public section

open CategoryTheory MonoidalCategory ExactPairing BraidedCategory TauCeti
namespace Turaev94.WordEvalProofs
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Bend the second input and first output of a crossing around an exact pairing. -/
def bentCrossing (X D U : C) [ExactPairing X D] (f : U ⊗ X ⟶ X ⊗ U) : D ⊗ U ⟶ U ⊗ D :=
  𝟙 (D ⊗ U) ⊗≫ (D ⊗ U) ◁ η_ X D ⊗≫ (D ◁ f) ▷ D ⊗≫ ε_ X D ▷ (U ⊗ D) ⊗≫ 𝟙 (U ⊗ D)

/-- Bending a positive crossing gives the inverse braiding past the dual. -/
theorem bentCrossing_hom (X D U : C) [ExactPairing X D] :
    bentCrossing X D U (β_ U X).hom = (β_ U D).inv := by
  unfold bentCrossing
  calc
    _ = 𝟙 _ ⊗≫ D ◁ (U ◁ η_ X D ≫ (α_ U X D).inv ≫ (β_ U X).hom ▷ D) ⊗≫
        ε_ X D ▷ (U ⊗ D) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D ◁ η_ X D ▷ U ⊗≫
        ((D ⊗ X) ◁ (β_ U D).inv ≫ ε_ X D ▷ (U ⊗ D)) ⊗≫ 𝟙 _ := by
      rw [whiskerLeft_comp_braiding_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ (D ◁ η_ X D ⊗≫ ε_ X D ▷ D) ▷ U ⊗≫ (β_ U D).inv := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

/-- Bending the inverse crossing gives the forward braiding past the dual. -/
theorem bentCrossing_inv (X D U : C) [ExactPairing X D] :
    bentCrossing X D U (β_ X U).inv = (β_ D U).hom := by
  exact @bentCrossing_hom C _ _ (reverseBraiding C) X D U _

variable [RigidCategory C] [BalancedCategory C] [RibbonCategory C]

open BalancedCategory in
private theorem coevaluation_double_crossing (V : C) :
    η_ V Vᘁ ≫ (β_ Vᘁ V).inv ≫ (β_ V Vᘁ).inv =
      η_ V Vᘁ ≫ (twist.hom.app V ≫ twist.hom.app V) ▷ Vᘁ := by
  rw [← Category.assoc, comp_inv_braiding (η_ V Vᘁ), Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, tensorHom_def', ← Category.assoc, RibbonCategory.coevaluation_comp_twist,
    Category.assoc, comp_whiskerRight]
  rfl

/-- Turaev I.(3.2.h), with the endpoint unitors removed. -/
theorem double_curl_eq_twist_squared (V : C) :
    𝟙 V ⊗≫ (η_ V Vᘁ ≫ (β_ Vᘁ V).inv) ▷ V ⊗≫
      Vᘁ ◁ (β_ V V).hom ⊗≫ ε_ V Vᘁ ▷ V ⊗≫ 𝟙 V =
        BalancedCategory.twist.hom.app V ≫ BalancedCategory.twist.hom.app V := by
  let θ : V ⟶ V := BalancedCategory.twist.hom.app V
  calc
    _ = 𝟙 V ⊗≫ (η_ V Vᘁ ≫ (β_ Vᘁ V).inv) ▷ V ⊗≫
        (Vᘁ ◁ (β_ V V).hom ≫ (α_ Vᘁ V V).inv ≫ ε_ V Vᘁ ▷ V) ⊗≫ 𝟙 V := by monoidal
    _ = 𝟙 V ⊗≫ (η_ V Vᘁ ≫ (β_ Vᘁ V).inv ≫ (β_ V Vᘁ).inv) ▷ V ⊗≫
        V ◁ ε_ V Vᘁ ⊗≫ 𝟙 V := by
      rw [whiskerLeft_braiding_comp_whiskerRight]; monoidal
    _ = 𝟙 V ⊗≫ η_ V Vᘁ ▷ V ⊗≫
        ((θ ≫ θ) ▷ (Vᘁ ⊗ V) ≫ V ◁ ε_ V Vᘁ) ⊗≫ 𝟙 V := by
      rw [coevaluation_double_crossing]; dsimp only [θ]; monoidal
    _ = 𝟙 V ⊗≫ (η_ V Vᘁ ▷ V ⊗≫ V ◁ ε_ V Vᘁ) ⊗≫ (θ ≫ θ) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; dsimp only [θ]; monoidal

end Turaev94.WordEvalProofs
