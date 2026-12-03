/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.ModularProofs.Balancing

/-!
# Modular matrix identities
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
  [MonoidalLinear K C] {I : Type t}

namespace ModularCategory

variable [Fintype I] [DecidableEq I] (F : ModularCategory K C I)

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

theorem twistUnit_dual (i : I) : F.twistUnit (F.dual i) = F.twistUnit i := by
  let e := F.dualIso i
  let θ (X : C) : X ⟶ X := BalancedCategory.twist.hom.app X
  have ht (j : I) : F.scalarTrace (θ (F.obj j)) = (F.twistUnit j).val * F.colorDim j := by
    have h : (F.twistUnit j).val • 𝟙 _ = θ (F.obj j) :=
      congrArg End.asHom (F.algebraMap_twistUnit j)
    rw [← h, F.scalarTrace_smul]
    rfl
  apply Units.ext
  apply (F.isUnit_colorDim i).mul_left_inj.mp
  rw [← ht i, ← F.colorDim_dual i, ← ht]
  apply F.unitSchur.injective
  simp only [TuraevColors.algebraMap_scalarTrace, ribbonTrace]
  apply congrArg End.of
  rw [← TauCeti.trace_conj e]
  have hn : θ _ ≫ e.hom = e.hom ≫ θ _ := (BalancedCategory.twist.hom.naturality e.hom).symm
  rw [hn, e.inv_hom_id_assoc]
  exact (congrArg TauCeti.trace (RibbonCategory.twist_rightDual (F.obj i))).trans
    (TauCeti.trace_rightAdjointMate _)

theorem dualityMatrix_mul_apply (M : Matrix I I K) (i j : I) :
    (F.dualityMatrix * M) i j = M (F.dual i) j := by
  simp [Matrix.mul_apply, TuraevColors.dualityMatrix, ite_mul]

theorem dualityMatrix_sq : F.dualityMatrix ^ 2 = 1 := by
  nontriviality K
  ext i j
  rw [sq, F.dualityMatrix_mul_apply]
  simp only [TuraevColors.dualityMatrix, F.dual_dual, Matrix.one_apply]

theorem dualityMatrix_commute_hopfLinkMatrix : Commute F.dualityMatrix F.hopfLinkMatrix := by
  obtain ⟨G, hG⟩ := F.isUnit_globalDimension
  have h : F.globalDimension • (F.dualityMatrix * F.hopfLinkMatrix) =
      F.globalDimension • (F.hopfLinkMatrix * F.dualityMatrix) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← F.hopfLinkMatrix_sq, sq, Matrix.mul_assoc]
  rw [← hG] at h
  change F.dualityMatrix * F.hopfLinkMatrix = F.hopfLinkMatrix * F.dualityMatrix
  simpa only [smul_smul, G.inv_val, one_smul] using congrArg (G.inv • ·) h

theorem dualityMatrix_commute_twistMatrix (p : ℤ) : Commute F.dualityMatrix (F.twistMatrix p) := by
  ext i j
  rw [F.dualityMatrix_mul_apply, TuraevColors.twistMatrix, Matrix.diagonal_mul,
    Matrix.diagonal_apply]
  by_cases h : F.dual i = j
  · subst j
    simp [TuraevColors.dualityMatrix, F.twistUnit_dual]
  · simp [TuraevColors.dualityMatrix, h]

theorem twistMatrix_mul_neg (p : ℤ) : F.twistMatrix p * F.twistMatrix (-p) = 1 := by
  simp only [TuraevColors.twistMatrix, Matrix.diagonal_mul_diagonal, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, Matrix.diagonal_one]

/-- Turaev II.3.8.c, before cancellation of the positive Gauss sum. -/
theorem hopfLinkMatrix_twist_mul :
    F.hopfLinkMatrix * F.twistMatrix 1 * F.hopfLinkMatrix =
      F.framedUnknotSum 1 •
        (F.twistMatrix (-1) * F.dualityMatrix * F.hopfLinkMatrix * F.twistMatrix (-1)) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_assoc (F.twistMatrix (-1))]
  simp only [TuraevColors.twistMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, zpow_one,
    zpow_neg_one, F.dualityMatrix_mul_apply, smul_eq_mul]
  apply (F.twistUnit i).isUnit.mul_right_inj.mp
  calc
    _ = ∑ k, ((F.twistUnit i).val * (F.twistUnit k).val * F.hopfLinkMatrix i k) *
        F.hopfLinkMatrix k j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ x, ((F.twistUnit x).val * F.colorDim x) *
        (F.fusionMatrix (F.dual i) * F.hopfLinkMatrix) x j := by
      simp only [F.twist_mul_hopfLinkMatrix, F.fusionMatrix_dual i, Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      exact fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = F.hopfScalar (F.obj (F.dual i)) j *
        ((F.twistUnit j).inv * (F.colorDim j * F.framedUnknotSum 1)) := by
      rw [← F.sum_twist_colorDim_hopfLinkMatrix, Finset.mul_sum]
      simp only [F.fusionMatrix_mul_hopfLinkMatrix_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = _ := by
      rw [F.hopfLinkMatrix_eq_hopfScalar_mul]
      change _ = (F.twistUnit i).val * (_ * (((F.twistUnit i).inv * _) * _))
      linear_combination (F.twistUnit j).inv * F.hopfScalar (F.obj (F.dual i)) j *
        F.colorDim j * F.framedUnknotSum 1 * (F.twistUnit i).val_inv.symm

end ModularCategory

end Turaev94
