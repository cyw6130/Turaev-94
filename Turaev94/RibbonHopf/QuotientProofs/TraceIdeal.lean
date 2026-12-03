/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Quasimodular
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient

/-!
# Closing one strand in the trace pairing

The right partial trace evaluates the inner loop of the trace on a tensor product.
This gives closure of the trace radical under whiskering (Turaev XI.4.1.1).
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Close a right-hand strand using the specified pair of cups and caps. -/
def rightPartialTraceOfPairings {X Z Y B : C} [ExactPairing Y B] [ExactPairing B Y]
    (f : X ⊗ Y ⟶ Z ⊗ Y) : X ⟶ Z :=
  (ρ_ X).inv ≫ X ◁ η_ Y B ≫ (α_ X Y B).inv ≫ f ▷ B ≫ (α_ Z Y B).hom ≫
    Z ◁ ε_ B Y ≫ (ρ_ Z).hom

private theorem partialTrace_whiskerRight_comp {X Z W Y B : C}
    [ExactPairing Y B] [ExactPairing B Y] (f : X ⟶ Z) (g : Z ⊗ Y ⟶ W ⊗ Y) :
    rightPartialTraceOfPairings (B := B) (f ▷ Y ≫ g) =
      f ≫ rightPartialTraceOfPairings (B := B) g := by
  unfold rightPartialTraceOfPairings
  calc _ = (ρ_ X).inv ≫ (X ◁ η_ Y B ≫ f ▷ (Y ⊗ B)) ≫ (α_ Z Y B).inv ≫ g ▷ B ≫
        (α_ W Y B).hom ≫ W ◁ ε_ B Y ≫ (ρ_ W).hom := by monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

private theorem trace_tensor_pairings {X A Y B : C}
    [ExactPairing A X] [ExactPairing X A] [ExactPairing B Y] [ExactPairing Y B]
    (f : X ⊗ Y ⟶ X ⊗ Y) :
    η_ (X ⊗ Y) (B ⊗ A) ≫ f ▷ (B ⊗ A) ≫ ε_ (B ⊗ A) (X ⊗ Y) =
      η_ X A ≫ rightPartialTraceOfPairings (B := B) f ▷ A ≫ ε_ A X := by
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  unfold rightPartialTraceOfPairings
  monoidal

variable [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- The morphism obtained by closing the right tensor factor with its pivotal cap. -/
noncomputable def rightPartialTrace {X Z Y : C} (f : X ⊗ Y ⟶ Z ⊗ Y) : X ⟶ Z :=
  @rightPartialTraceOfPairings C _ _ X Z Y Yᘁ _ (pivotalExactPairing Y) f

/-- Closing the right factor and then the left gives the trace of the original morphism. -/
theorem ribbonTrace_rightPartialTrace {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) :
    ribbonTrace (rightPartialTrace f) = ribbonTrace f := by
  rw [ribbonTrace, ribbonTrace, trace_eq_rightTrace, trace_eq_rightTrace, rightTrace_def,
    rightTrace_def, pivotalExactPairing_tensor_evaluation, ← whisker_exchange_assoc,
    coevaluation_comp_whiskerLeft_rightDualTensorIso_hom_assoc]
  exact (@trace_tensor_pairings C _ _ X Xᘁ Y Yᘁ
    (pivotalExactPairing X) _ (pivotalExactPairing Y) _ f).symm

omit [RibbonCategory C] in
theorem rightPartialTrace_whiskerRight_comp {X Z W Y : C} (f : X ⟶ Z) (g : Z ⊗ Y ⟶ W ⊗ Y) :
    rightPartialTrace (f ▷ Y ≫ g) = f ≫ rightPartialTrace g :=
  @partialTrace_whiskerRight_comp C _ _ X Z W Y Yᘁ _ (pivotalExactPairing Y) f g

variable (C) [Preadditive C] [MonoidalPreadditive C]

/-- The trace radical as a tensor ideal (Turaev XI.4.1.1). -/
def negligibleMonoidalIdeal : MonoidalIdeal C where
  toMorphismIdeal := negligibleIdeal C
  whiskerRight_mem W hf g := by
    change ribbonTrace (_ ≫ g) = 0
    rw [← ribbonTrace_rightPartialTrace, rightPartialTrace_whiskerRight_comp]
    exact hf _
  whiskerLeft_mem W {X Y} {f} hf g := by
    change ribbonTrace (W ◁ f ≫ g) = 0
    have h : W ◁ f = (β_ W X).hom ≫ f ▷ W ≫ (β_ W Y).inv := by
      rw [← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h, Category.assoc, ribbonTrace, trace_comm]
    simp only [Category.assoc]
    change ribbonTrace (f ▷ W ≫ _) = 0
    rw [← ribbonTrace_rightPartialTrace, rightPartialTrace_whiskerRight_comp]
    exact hf _

end Turaev94
