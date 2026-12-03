/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon

/-!
# Turaev families over a commutative ring
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory MonoidalCategory TauCeti
open scoped BigOperators

universe w v u t

noncomputable section

/-- A dominating family of scalar colours in a linear ribbon category. -/
structure TuraevFamily (K : Type w) [CommRing K] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
    [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
    [MonoidalLinear K C] (I : Type t) [Fintype I] where
  obj : I → C
  unitColor : I
  unitIso : obj unitColor ≅ 𝟙_ C
  dual : I → I
  dualIso : ∀ i, obj (dual i) ≅ (obj i)ᘁ
  dual_involutive : Function.Involutive dual
  distinct : ∀ i j, Nonempty (obj i ≅ obj j) → i = j
  schur : ∀ i, Function.Bijective (algebraMap K (End (obj i)))
  unitSchur : Function.Bijective (algebraMap K (End (𝟙_ C)))
  dominates : ∀ X : C, ∃ (n : ℕ) (s : Fin n → I)
    (g : ∀ r, X ⟶ obj (s r)) (f : ∀ r, obj (s r) ⟶ X), ∑ r, g r ≫ f r = 𝟙 X

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

namespace TuraevFamily

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t} [Fintype I] (F : TuraevFamily K C I)

/-- Read a categorical trace through the unit's structure map. -/
def scalarTrace {X : C} (f : X ⟶ X) : K :=
  (Equiv.ofBijective (algebraMap K (End (𝟙_ C))) F.unitSchur).symm (End.of (TauCeti.trace f))

/-- The categorical dimension of a color. -/
def colorDim (i : I) : K := F.scalarTrace (𝟙 (F.obj i))

/-- Read both components of the twist isomorphism through the Schur map. -/
def twistUnit (i : I) : Kˣ :=
  let e := RingEquiv.ofBijective (algebraMap K (End (F.obj i))) (F.schur i)
  Units.map e.symm.toMonoidHom
    ((Aut.unitsEndEquivAut _).symm (.of (BalancedCategory.twist.app (F.obj i))))

/-- Trace of positive double braiding. -/
def hopfLinkMatrix : Matrix I I K := fun i j ↦
  F.scalarTrace ((β_ (F.obj i) (F.obj j)).hom ≫ (β_ (F.obj j) (F.obj i)).hom)

@[simp]
theorem algebraMap_scalarTrace {X : C} (f : X ⟶ X) :
    algebraMap K (End (𝟙_ C)) (F.scalarTrace f) = End.of (TauCeti.trace f) :=
  (Equiv.ofBijective _ F.unitSchur).apply_symm_apply _

@[simp]
theorem algebraMap_twistUnit (i : I) :
    algebraMap K (End (F.obj i)) (F.twistUnit i).val =
      End.of (BalancedCategory.twist.hom.app (F.obj i)) :=
  (RingEquiv.ofBijective _ (F.schur i)).apply_symm_apply _

theorem hopfLinkMatrix_symm (i j : I) : F.hopfLinkMatrix i j = F.hopfLinkMatrix j i := by
  unfold hopfLinkMatrix scalarTrace
  rw [TauCeti.trace_comm]

/-- Sum of squared color dimensions. -/
def globalDimension : K := ∑ i, F.colorDim i ^ 2

/-- Exponents +1 and -1 give the two Gauss sums, and 0 gives the global dimension. -/
def framedUnknotSum (p : ℤ) : K :=
  ∑ i, ((F.twistUnit i ^ p : Kˣ) : K) * F.colorDim i ^ 2

/-- A chosen square root of the global dimension. -/
structure RankChoice where
  D : K
  sq : D ^ 2 = F.globalDimension

variable [DecidableEq I]

/-- Invertibility of the Hopf link matrix over the ground ring. -/
def IsModular : Prop := IsUnit F.hopfLinkMatrix.det

/-- Permutation matrix of the dual color involution. -/
def dualityMatrix : Matrix I I K := fun i j ↦ if i = F.dual j then 1 else 0

/-- Diagonal action of integral powers of the twist. -/
def twistMatrix (p : ℤ) : Matrix I I K :=
  Matrix.diagonal fun i ↦ ((F.twistUnit i ^ p : Kˣ) : K)

omit [DecidableEq I] in
@[simp]
theorem framedUnknotSum_zero : F.framedUnknotSum 0 = F.globalDimension := by
  simp only [framedUnknotSum, zpow_zero, Units.val_one, one_mul, globalDimension]

end TuraevFamily

end

end QuantumTopology
