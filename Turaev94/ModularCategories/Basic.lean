/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Turaev94.RibbonCategories.Basic

/-!
# Simple colors, semisimplicity and modularity

Turaev (1994), II.1.2–1.4, II.2.2, II.3.8–3.9 and II.4.1.
The ground ring acts by scalars on the unit. The family may be infinite
until a finite color sum or the modularity axiom is used.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti
open scoped BigOperators

universe w v u t

noncomputable section

/-- A normalized, dual-closed family of scalar colors in a linear ribbon category. -/
structure TuraevColors (K : Type w) [CommRing K] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
    [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
    [MonoidalLinear K C] (I : Type t) where
  obj : I → C
  unitColor : I
  unit_eq : obj unitColor = 𝟙_ C
  dual : I → I
  dualIso : ∀ i, obj (dual i) ≅ (obj i)ᘁ
  schur : ∀ i, Function.Bijective (algebraMap K (End (obj i)))

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

namespace TuraevColors

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t} (F : TuraevColors K C I)

include F in
/-- The unit has scalar endomorphisms by normalization and simplicity. -/
theorem unitSchur : Function.Bijective (algebraMap K (End (𝟙_ C))) :=
  F.unit_eq ▸ F.schur F.unitColor

/-- Read a categorical trace through the unit's structure map. -/
def scalarTrace {X : C} (f : X ⟶ X) : K :=
  (Equiv.ofBijective (algebraMap K (End (𝟙_ C))) F.unitSchur).symm (End.of (ribbonTrace f))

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
    algebraMap K (End (𝟙_ C)) (F.scalarTrace f) = End.of (ribbonTrace f) :=
  (Equiv.ofBijective _ F.unitSchur).apply_symm_apply _

@[simp]
theorem algebraMap_twistUnit (i : I) :
    algebraMap K (End (F.obj i)) (F.twistUnit i).val =
      End.of (BalancedCategory.twist.hom.app (F.obj i)) :=
  (RingEquiv.ofBijective _ (F.schur i)).apply_symm_apply _

theorem hopfLinkMatrix_symm (i j : I) : F.hopfLinkMatrix i j = F.hopfLinkMatrix j i := by
  unfold hopfLinkMatrix scalarTrace ribbonTrace
  rw [TauCeti.trace_comm]

/-- Isomorphic colors give the same row of the Hopf-link matrix (II.1.4). -/
theorem hopfLinkMatrix_row_eq_of_iso {i j : I}
    (e : F.obj i ≅ F.obj j) : F.hopfLinkMatrix i = F.hopfLinkMatrix j := by
  funext r
  apply F.unitSchur.injective
  simp only [TuraevColors.hopfLinkMatrix, TuraevColors.algebraMap_scalarTrace, ribbonTrace]
  apply congrArg End.of
  rw [← TauCeti.trace_conj (whiskerRightIso e (F.obj r))]
  simp only [whiskerRightIso_inv, whiskerRightIso_hom, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right_assoc,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

variable [Fintype I]

/-- Sum of squared color dimensions. -/
def globalDimension : K := ∑ i, F.colorDim i ^ 2

/-- Exponents +1 and -1 give the two Gauss sums, and 0 gives the global dimension. -/
def framedUnknotSum (p : ℤ) : K :=
  ∑ i, ((F.twistUnit i ^ p : Kˣ) : K) * F.colorDim i ^ 2

/-- The anomaly Δ of II.1.6, the negative unit-framed unknot sum. -/
def anomaly : K := F.framedUnknotSum (-1)

/-- A chosen square root of the global dimension. -/
structure RankChoice where
  D : K
  sq : D ^ 2 = F.globalDimension

variable [DecidableEq I]

/-- Kronecker delta comparing the dual label of i to j (II.3.9). -/
def dualityMatrix : Matrix I I K := fun i j ↦ if F.dual i = j then 1 else 0

/-- Diagonal action of integral powers of the twist. -/
def twistMatrix (p : ℤ) : Matrix I I K :=
  Matrix.diagonal fun i ↦ ((F.twistUnit i ^ p : Kˣ) : K)

omit [DecidableEq I] in
@[simp]
theorem framedUnknotSum_zero : F.framedUnknotSum 0 = F.globalDimension := by
  simp only [framedUnknotSum, zpow_zero, Units.val_one, one_mul, globalDimension]

end TuraevColors

variable (K : Type w) [CommRing K] (C : Type u) [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  (I : Type t)

/-- Identity decompositions expressing domination in II.1.3. -/
structure TuraevFamily extends TuraevColors K C I where
  dominates : ∀ X : C, ∃ (n : ℕ) (s : Fin n → I)
    (g : ∀ r, X ⟶ obj (s r)) (f : ∀ r, obj (s r) ⟶ X), ∑ r, g r ≫ f r = 𝟙 X

/-- Turaev's semisimple category, with Schur's axiom for distinct colors (II.4.1). -/
structure SemisimpleCategory extends TuraevFamily K C I where
  hom_eq_zero : ∀ i j, i ≠ j → ∀ f : obj i ⟶ obj j, f = 0

/-- Turaev's modular category with a finite family and an invertible Hopf-link matrix (II.1.4). -/
structure ModularCategory [Fintype I] [DecidableEq I] extends TuraevFamily K C I where
  nondegenerate : IsUnit toTuraevFamily.hopfLinkMatrix.det

variable {K C I}

/-- The nondegeneracy axiom separates the labels over a nontrivial ground ring (II.1.4). -/
theorem ModularCategory.eq_of_color_iso [Fintype I] [DecidableEq I] [Nontrivial K]
    (F : ModularCategory K C I) {i j : I} (e : F.obj i ≅ F.obj j) : i = j := by
  by_contra hij
  exact F.nondegenerate.ne_zero (Matrix.det_zero_of_row_eq hij (F.hopfLinkMatrix_row_eq_of_iso e))

/-- The dual-color operation is involutive by the double-dual isomorphism (II.1.4). -/
@[simp]
theorem ModularCategory.dual_dual [Fintype I] [DecidableEq I] [Nontrivial K]
    (F : ModularCategory K C I) (i : I) : F.dual (F.dual i) = i :=
  F.eq_of_color_iso (F.dualIso (F.dual i) ≪≫ (F.dualIso i).rightAdjointMate.symm ≪≫
    (pivotalIsoApp (F.obj i)).symm)

end

end Turaev94
