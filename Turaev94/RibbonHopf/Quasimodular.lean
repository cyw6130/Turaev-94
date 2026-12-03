/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic

/-!
# Quasimodular categories

Turaev XI.4.1 and XI.4.3 define the radical of the trace pairing and
domination modulo that radical. Normalization, duality and nondegeneracy
are the same as in II.1.4.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

section TraceIdeal

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [BalancedCategory C] [RibbonCategory C] [Preadditive C]

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- The radical of the categorical trace pairing. -/
def IsNegligibleMorphism {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, TauCeti.trace (f ≫ g) = 0

/-- An object whose every endomorphism has zero categorical trace. -/
def IsNegligibleObj (X : C) : Prop := ∀ f : X ⟶ X, TauCeti.trace f = 0

@[simp]
theorem isNegligibleMorphism_id_iff (X : C) : IsNegligibleMorphism (𝟙 X) ↔ IsNegligibleObj X := by
  simp only [IsNegligibleMorphism, IsNegligibleObj, Category.id_comp]

variable (C) [MonoidalPreadditive C]

/-- The two-sided ideal used for purification. -/
def negligibleIdeal : MorphismIdeal C where
  hom X Y :=
    { carrier := {f : X ⟶ Y | IsNegligibleMorphism f}
      zero_mem' := fun g ↦ by rw [Limits.zero_comp, TauCeti.trace_zero]
      add_mem' := fun hf hf' g ↦ by
        rw [Preadditive.add_comp, TauCeti.trace_add, hf g, hf' g, zero_add]
      neg_mem' := fun hf g ↦ by rw [Preadditive.neg_comp, TauCeti.trace_neg, hf g, neg_zero] }
  comp_mem_left {X Y Z} f {g} hg h := by
    rw [Category.assoc, TauCeti.trace_comm, Category.assoc]
    exact hg (h ≫ f)
  comp_mem_right {X Y Z} {f} g hf h := by
    rw [Category.assoc]
    exact hf (g ≫ h)

/-- The category whose homs are taken modulo the trace radical (Turaev XI.4.2). -/
abbrev PurifiedCategory := (negligibleIdeal C).Quotient

/-- The quotient functor of purification, identical on objects. -/
abbrev purification : C ⥤ PurifiedCategory C := (negligibleIdeal C).quotientFunctor

@[simp]
theorem purification_map_eq_zero_iff {X Y : C} {f : X ⟶ Y} :
    (purification C).map f = 0 ↔ IsNegligibleMorphism f :=
  (negligibleIdeal C).quotientFunctor_map_eq_zero_iff

end TraceIdeal

universe u v w t

/-- Resolution of an object's identity modulo negligible endomorphisms (XI.4.3). -/
def QuasidominatedBy {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C]
    {I : Type t} (V : I → C) (X : C) : Prop :=
  ∃ (n : ℕ) (s : Fin n → I) (g : ∀ i, X ⟶ V (s i)) (f : ∀ i, V (s i) ⟶ X),
    IsNegligibleMorphism (𝟙 X - ∑ i, g i ≫ f i)

/-- Turaev XI.4.3, the three unchanged color axioms and quasidomination. -/
structure QuasimodularCategory (K : Type w) [CommRing K] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
    [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
    [MonoidalLinear K C] (I : Type t) [Fintype I] [DecidableEq I] extends TuraevColors K C I where
  quasidominates : ∀ X, QuasidominatedBy obj X
  nondegenerate : IsUnit toTuraevColors.hopfLinkMatrix.det

end Turaev94
