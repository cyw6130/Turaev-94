/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.MultiplicityProofs.HopfOperator

/-!
# Modularity implies the Schur axiom
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

attribute [local instance] pivotalOfBalanced

namespace ModularCategory

variable [Fintype I] [DecidableEq I] (F : ModularCategory K C I)

private theorem inv_row_mul_col (j r : I) :
    ∑ i, F.hopfLinkMatrix⁻¹ j i * F.hopfLinkMatrix i r = (1 : Matrix I I K) j r :=
  congrFun (congrFun (F.hopfLinkMatrix.nonsing_inv_mul F.nondegenerate) j) r

/-- Each column of S is divisible by the dimension of its open color (II.1.4). -/
theorem isUnit_colorDim (r : I) : IsUnit (F.colorDim r) := by
  apply isUnit_of_dvd_one
  use (∑ i, F.hopfLinkMatrix⁻¹ r i * F.hopfScalar (F.obj i) r)
  symm
  rw [mul_comm, Finset.sum_mul]
  simp_rw [mul_assoc, ← F.hopfLinkMatrix_eq_hopfScalar_mul]
  exact (F.inv_row_mul_col r r).trans (Matrix.one_apply_eq r)

theorem hom_eq_zero {j r : I} (h : j ≠ r) (f : F.obj j ⟶ F.obj r) : f = 0 := by
  obtain ⟨u, hu⟩ := F.isUnit_colorDim j
  obtain ⟨v, hv⟩ := F.isUnit_colorDim r
  have slide (i : I) :
      (F.hopfLinkMatrix i j * u.inv) • f = (F.hopfLinkMatrix i r * v.inv) • f := by
    have e := hopfOperator_naturality f (F.obj i)
    rw [F.hopfOperator_eq_smul, F.hopfOperator_eq_smul, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp,
      F.hopfScalar_eq_mul_inv i j u hu, F.hopfScalar_eq_mul_inv i r v hv] at e
    exact e.symm
  have orth (s : I) (b : K) :
      ∑ i, F.hopfLinkMatrix⁻¹ j i • ((F.hopfLinkMatrix i s * b) • f) =
        (1 : Matrix I I K) j s • (b • f) := by
    rw [← F.inv_row_mul_col, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul, mul_smul]
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    congrArg (F.hopfLinkMatrix⁻¹ j i • ·) (slide i)
  rw [orth, orth, Matrix.one_apply_eq, Matrix.one_apply_ne h, one_smul, zero_smul] at e
  simpa only [← mul_smul, u.val_inv, one_smul, smul_zero] using congrArg (u.val • ·) e

/-- Turaev II.1.5. The invertible Hopf matrix separates the simple colors. -/
def toSemisimpleCategory : SemisimpleCategory K C I where
  toTuraevFamily := F.toTuraevFamily
  hom_eq_zero _ _ h f := F.hom_eq_zero h f

end ModularCategory

end Turaev94
