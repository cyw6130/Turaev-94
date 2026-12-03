/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.MultiplicityProofs.PartialTrace
public import Turaev94.ModularCategories.MultiplicityProofs.Schur

/-!
# The Hopf encircling operator of Turaev II.1.5
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

open BraidedCategory

/-- Positive monodromy on two strands. -/
def monodromy (A X : C) : A ⊗ X ⟶ A ⊗ X := (β_ A X).hom ≫ (β_ X A).hom

theorem monodromy_naturality {A B : C} (f : A ⟶ B) (X : C) :
    f ▷ X ≫ monodromy B X = monodromy A X ≫ f ▷ X := by
  simp only [monodromy, Category.assoc, braiding_naturality_left_assoc, braiding_naturality_right]

private theorem monodromy_tensor_conj (A X Y : C) :
    (α_ A X Y).hom ≫ monodromy A (X ⊗ Y) ≫ (α_ A X Y).inv =
      (β_ A X).hom ▷ Y ≫
        ((α_ X A Y).hom ≫ X ◁ monodromy A Y ≫ (α_ X A Y).inv) ≫ (β_ X A).hom ▷ Y := by
  simp only [monodromy, braiding_tensor_left_hom, braiding_tensor_right_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_comp]

section

variable [RigidCategory C] [PivotalCategory C]

/-- The operator on the open strand A encircled by the color X in Figure II.1.1. -/
noncomputable def hopfOperator (X A : C) : A ⟶ A :=
  partialTraceRight X (monodromy A X)

theorem hopfOperator_naturality {A B : C} (f : A ⟶ B) (X : C) :
    f ≫ hopfOperator X B = hopfOperator X A ≫ f := by
  rw [hopfOperator, hopfOperator, ← partialTraceRight_whiskerRight_comp,
    ← partialTraceRight_comp_whiskerRight, monodromy_naturality]

end

variable {K : Type w} [CommRing K] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

namespace TuraevColors

variable (F : TuraevColors K C I)

/-- The scalar of the open Hopf tangle on a simple strand. -/
noncomputable def hopfScalar (X : C) (r : I) : K :=
  F.schurScalar r (hopfOperator X (F.obj r))

theorem hopfOperator_eq_smul (X : C) (r : I) :
    hopfOperator X (F.obj r) = F.hopfScalar X r • 𝟙 _ :=
  (F.schurScalar_smul_id_eq_self _ _).symm

theorem scalarTrace_partialTraceRight {A X : C} (f : A ⊗ X ⟶ A ⊗ X) :
    F.scalarTrace (partialTraceRight X f) = F.scalarTrace f := by
  unfold scalarTrace ribbonTrace
  rw [trace_eq_rightTrace, rightTrace_partialTraceRight, ← trace_eq_rightTrace]

theorem hopfLinkMatrix_eq_hopfScalar_mul (i r : I) :
    F.hopfLinkMatrix i r = F.hopfScalar (F.obj i) r * F.colorDim r := by
  rw [F.hopfLinkMatrix_symm]
  change F.scalarTrace (monodromy _ _) = _
  rw [← F.scalarTrace_partialTraceRight]
  change F.scalarTrace (hopfOperator _ _) = _
  exact F.scalarTrace_eq_schurScalar_mul _

theorem hopfScalar_eq_mul_inv (i r : I) (d : Kˣ) (hd : d.val = F.colorDim r) :
    F.hopfScalar (F.obj i) r = F.hopfLinkMatrix i r * d.inv := by
  rw [F.hopfLinkMatrix_eq_hopfScalar_mul, ← hd, mul_assoc, d.val_inv, mul_one]

theorem scalarTrace_monodromy_comm (A X : C) :
    F.scalarTrace (monodromy A X) = F.scalarTrace (monodromy X A) :=
  F.scalarTrace_comp_comm _ _

/-- Closing both colors in Figure II.4.1 leaves the two encircling operators on A. -/
theorem scalarTrace_monodromy_tensor_eq_trace_comp (A X Y : C) :
    F.scalarTrace (monodromy A (X ⊗ Y)) =
      F.scalarTrace (hopfOperator X A ≫ hopfOperator Y A) := by
  have h (f : A ⊗ (X ⊗ Y) ⟶ A ⊗ (X ⊗ Y)) :
      F.scalarTrace f = F.scalarTrace ((α_ A X Y).hom ≫ f ≫ (α_ A X Y).inv) := by
    unfold scalarTrace ribbonTrace
    rw [← trace_conj (α_ A X Y).symm f]
    rfl
  rw [h, monodromy_tensor_conj, ← F.scalarTrace_partialTraceRight,
    partialTraceRight_whiskerRight_comp, partialTraceRight_comp_whiskerRight,
    partialTraceRight_whiskerLeft]
  change F.scalarTrace ((β_ A X).hom ≫ (X ◁ hopfOperator Y A) ≫ (β_ X A).hom) = _
  rw [braiding_naturality_right, ← Category.assoc, ← F.scalarTrace_partialTraceRight,
    partialTraceRight_comp_whiskerRight]
  rfl

theorem scalarTrace_monodromy_tensor (X Y : C) (r : I) :
    F.scalarTrace (monodromy (F.obj r) (X ⊗ Y)) =
      F.hopfScalar Y r * F.scalarTrace (monodromy (F.obj r) X) := by
  rw [F.scalarTrace_monodromy_tensor_eq_trace_comp, F.hopfOperator_eq_smul Y r,
    Linear.comp_smul, Category.comp_id, F.scalarTrace_smul, hopfOperator,
    F.scalarTrace_partialTraceRight]

end TuraevColors

end Turaev94
