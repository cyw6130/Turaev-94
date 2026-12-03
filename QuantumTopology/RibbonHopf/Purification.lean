/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.RibbonHopf.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.HopfAlgebra.Module.Dual
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic

/-!
# Negligible morphisms and modular Hopf data
A negligible object pairs to zero with every endomorphism. The module-level
decomposition uses the coproduct tensor action and the antipode dual.
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
open scoped TensorProduct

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
      zero_mem' := fun g ↦ by rw [zero_comp, TauCeti.trace_zero]
      add_mem' := fun hf hf' g ↦ by
        rw [Preadditive.add_comp, TauCeti.trace_add, hf g, hf' g, zero_add]
      neg_mem' := fun hf g ↦ by rw [Preadditive.neg_comp, TauCeti.trace_neg, hf g, neg_zero] }
  comp_mem_left {X Y Z} f {g} hg h := by
    rw [Category.assoc, TauCeti.trace_comm, Category.assoc]
    exact hg (h ≫ f)
  comp_mem_right {X Y Z} {f} g hf h := by
    rw [Category.assoc]
    exact hf (g ≫ h)

end TraceIdeal

universe u v w
variable (K : Type u) [CommRing K] (A : Type v) [Ring A] [HopfAlgebra K A]

/-- A left representation with finite projective underlying ground module. -/
structure FiniteProjectiveRep where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [baseModule : Module K carrier]
  [action : Module A carrier]
  [tower : IsScalarTower K A carrier]
  [finite : Module.Finite K carrier]
  [projective : Module.Projective K carrier]

attribute [instance] FiniteProjectiveRep.addCommGroup FiniteProjectiveRep.baseModule
  FiniteProjectiveRep.action FiniteProjectiveRep.tower FiniteProjectiveRep.finite
  FiniteProjectiveRep.projective

instance : CoeSort (FiniteProjectiveRep K A) (Type u) := ⟨FiniteProjectiveRep.carrier⟩

variable {K A} (H : RibbonHopfAlgebra K A)

open BialgebraModule

/-- Vanishing against every A-linear endomorphism, as in manuscript line 630. -/
def isNegligibleModule (Z : FiniteProjectiveRep K A) : Prop :=
  ∀ f : Z →ₗ[A] Z, H.quantumTrace (Algebra.lsmul K K Z) (f.restrictScalars K) = 0

/-- Quantum trace of the actual two-factor monodromy operator. -/
noncomputable def monodromyTrace (X Y : FiniteProjectiveRep K A) : K :=
  H.quantumTrace (tensorAction K A X Y)
    (tensorPairAction K A X Y (TensorLeg.flip K A H.rMatrix.val * H.rMatrix.val))

variable (I : Type w) [Fintype I] [DecidableEq I]

/-- A finite family of scalar simple representations with the four properties
of manuscript lines 637–649. Repeated summands and an empty sum are allowed. -/
structure ModularHopfDatum where
  obj : I → FiniteProjectiveRep K A
  schur (i : I) (f : obj i →ₗ[A] obj i) : ∃ k : K, ∀ x, f x = k • x
  unitColor : I
  unitIso : obj unitColor ≃ₗ[A] Trivial K A
  dual_closed (i : I) : ∃ j, Nonempty (obj j ≃ₗ[A] Dual K A (obj i))
  decompose (i j : I) : ∃ (n : ℕ) (s : Fin n → I) (Z : FiniteProjectiveRep K A),
    isNegligibleModule H Z ∧
      Nonempty (Tensor K A (obj i) (obj j) ≃ₗ[A] ((r : Fin n) → obj (s r)) × Z)
  modular : IsUnit (Matrix.of fun i j ↦ monodromyTrace H (obj i) (obj j)).det

namespace ModularHopfDatum

variable {I H}

/-- Quasidomination in Turaev XI.4.3. The error in the color resolution pairs
to zero with every endomorphism of the representation. -/
def Quasidominates (D : ModularHopfDatum H I) (X : FiniteProjectiveRep K A) : Prop :=
  ∃ (n : ℕ) (s : Fin n → I)
    (g : ∀ r, X →ₗ[A] D.obj (s r)) (f : ∀ r, D.obj (s r) →ₗ[A] X),
    ∀ h : X →ₗ[A] X, H.quantumTrace (Algebra.lsmul K K X)
      ((h ∘ₗ (LinearMap.id - ∑ r, f r ∘ₗ g r)).restrictScalars K) = 0

end ModularHopfDatum

end QuantumTopology
