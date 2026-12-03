/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor

/-!
# Closing the last strand of a pivotal morphism
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

open ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- Close the common right tensor factor using the cup and the pivotal cap. -/
noncomputable def partialTraceRight {A B : C} (X : C) (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ f ▷ Xᘁ ≫
    (α_ B X Xᘁ).hom ≫ B ◁ @evaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫ (ρ_ B).hom

theorem rightTrace_partialTraceRight {A X : C} (f : A ⊗ X ⟶ A ⊗ X) :
    rightTrace (partialTraceRight X f) = rightTrace f := by
  symm
  rw [rightTrace_def, pivotalExactPairing_tensor_evaluation, ← whisker_exchange_assoc,
    coevaluation_comp_whiskerLeft_rightDualTensorIso_hom_assoc, tensor_coevaluation,
    @tensor_evaluation C _ _ _ _ _ _ (pivotalExactPairing X) (pivotalExactPairing A),
    rightTrace_def, partialTraceRight]
  monoidal

theorem partialTraceRight_whiskerRight_comp {A B D X : C} (a : A ⟶ B)
    (f : B ⊗ X ⟶ D ⊗ X) :
    partialTraceRight X (a ▷ X ≫ f) = a ≫ partialTraceRight X f := by
  unfold partialTraceRight
  simp only [comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

theorem partialTraceRight_comp_whiskerRight {A B D X : C} (f : A ⊗ X ⟶ B ⊗ X)
    (a : B ⟶ D) :
    partialTraceRight X (f ≫ a ▷ X) = partialTraceRight X f ≫ a := by
  unfold partialTraceRight
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

theorem partialTraceRight_whiskerLeft (P : C) {A B X : C} (f : A ⊗ X ⟶ B ⊗ X) :
    partialTraceRight X ((α_ P A X).hom ≫ P ◁ f ≫ (α_ P B X).inv) =
      P ◁ partialTraceRight X f := by
  unfold partialTraceRight
  monoidal

end Turaev94
