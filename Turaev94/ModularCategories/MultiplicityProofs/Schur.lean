/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Basic

/-!
# Schur coordinates and the ground-ring trace
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

namespace TuraevColors

variable (F : TuraevColors K C I)

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- Schur coordinates on the endomorphisms of a color. -/
noncomputable def schurScalar (i : I) : (F.obj i ⟶ F.obj i) ≃ₗ[K] K :=
  ((LinearEquiv.ofBijective (Algebra.linearMap K (End (F.obj i))) (F.schur i)).trans
    End.linearEquiv).symm

@[simp]
theorem schurScalar_symm_apply (i : I) (a : K) :
    (F.schurScalar i).symm a = a • 𝟙 (F.obj i) := rfl

@[simp]
theorem schurScalar_smul_id (i : I) (a : K) : F.schurScalar i (a • 𝟙 _) = a :=
  (F.schurScalar i).apply_symm_apply a

@[simp]
theorem schurScalar_smul_id_eq_self (i : I) (f : F.obj i ⟶ F.obj i) :
    F.schurScalar i f • 𝟙 _ = f :=
  (F.schurScalar i).symm_apply_apply f

/-- The ribbon trace as a linear functional, in unit Schur coordinates. -/
noncomputable def scalarTraceLinear (X : C) : (X ⟶ X) →ₗ[K] K where
  toFun := F.scalarTrace
  map_add' f g := by
    apply F.unitSchur.injective
    rw [map_add, F.algebraMap_scalarTrace, F.algebraMap_scalarTrace, F.algebraMap_scalarTrace,
      ribbonTrace, TauCeti.trace_add]
    rfl
  map_smul' a f := by
    apply F.unitSchur.injective
    change algebraMap K _ (F.scalarTrace (a • f)) =
      (Algebra.linearMap K (End (𝟙_ C))) (a • F.scalarTrace f)
    rw [LinearMap.map_smul]
    change _ = a • algebraMap K _ (F.scalarTrace f)
    rw [F.algebraMap_scalarTrace, F.algebraMap_scalarTrace, ribbonTrace, TauCeti.trace_smul]
    rfl

@[simp]
theorem scalarTraceLinear_apply {X : C} (f : X ⟶ X) :
    F.scalarTraceLinear X f = F.scalarTrace f := rfl

theorem scalarTrace_smul {X : C} (a : K) (f : X ⟶ X) :
    F.scalarTrace (a • f) = a * F.scalarTrace f :=
  (F.scalarTraceLinear X).map_smul a f

theorem scalarTrace_sum {R : Type*} {X : C} (s : Finset R) (f : R → (X ⟶ X)) :
    F.scalarTrace (∑ r ∈ s, f r) = ∑ r ∈ s, F.scalarTrace (f r) :=
  map_sum (F.scalarTraceLinear X) f s

theorem scalarTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    F.scalarTrace (f ≫ g) = F.scalarTrace (g ≫ f) := by
  unfold scalarTrace ribbonTrace
  rw [TauCeti.trace_comm]

theorem scalarTrace_eq_schurScalar_mul {i : I} (f : F.obj i ⟶ F.obj i) :
    F.scalarTrace f = F.schurScalar i f * F.colorDim i := by
  calc
    F.scalarTrace f = F.scalarTrace (F.schurScalar i f • 𝟙 _) :=
      congrArg _ (F.schurScalar_smul_id_eq_self i f).symm
    _ = _ := F.scalarTrace_smul _ _

@[simp]
theorem colorDim_unitColor : F.colorDim F.unitColor = 1 := by
  apply F.unitSchur.injective
  rw [colorDim, F.algebraMap_scalarTrace, F.unit_eq, ribbonTrace, TauCeti.trace_unit, map_one]
  rfl

end TuraevColors

namespace SemisimpleCategory

variable (F : SemisimpleCategory K C I)

/-- The component through label k of a factorization through label j, and its diagonal scalar. -/
theorem exists_schur_components [DecidableEq I] (k j : I) {Z : C}
    (f : F.obj j ⟶ Z) (g : Z ⟶ F.obj j) :
    ∃ (a : F.obj k ⟶ Z) (b : Z ⟶ F.obj k),
      (∀ x, F.schurScalar k (x ≫ b) • a = x ≫ g ≫ f) ∧
      (∀ y, F.schurScalar k (a ≫ y) • b = g ≫ f ≫ y) ∧
      F.schurScalar k (a ≫ b) = if j = k then F.schurScalar j (f ≫ g) else 0 := by
  by_cases e : k = j
  · subst j
    refine ⟨f, g, ?_, ?_, by simp⟩
    · intro x
      rw [← Category.id_comp f, ← Linear.smul_comp, F.schurScalar_smul_id_eq_self,
        Category.id_comp, Category.assoc]
    · intro y
      conv_lhs => arg 2; rw [← Category.comp_id g]
      rw [← Linear.comp_smul, F.schurScalar_smul_id_eq_self]
  · refine ⟨0, 0, ?_, ?_, by simp [Ne.symm e]⟩
    · intro x
      rw [← Category.assoc, F.hom_eq_zero _ _ e (x ≫ g), Limits.zero_comp, smul_zero]
    · intro y
      rw [F.hom_eq_zero _ _ (Ne.symm e) (f ≫ y), Limits.comp_zero, smul_zero]

end SemisimpleCategory

end Turaev94
