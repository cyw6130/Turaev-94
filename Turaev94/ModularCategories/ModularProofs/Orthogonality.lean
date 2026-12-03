/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.ModularProofs.Fusion

/-!
# Orthogonality of the Hopf-link matrix over the ground ring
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

theorem hopfLinkMatrix_unitColor_right (i : I) : F.hopfLinkMatrix i F.unitColor = F.colorDim i :=
  (F.hopfLinkMatrix_symm _ _).trans (F.hopfLinkMatrix_unitColor_left _)

theorem hopfScalar_unitColor (i : I) : F.hopfScalar (F.obj i) F.unitColor = F.colorDim i := by
  simpa only [F.hopfLinkMatrix_eq_hopfScalar_mul, F.colorDim_unitColor, mul_one] using
    F.hopfLinkMatrix_unitColor_right i

theorem sum_colorDim_fusionMatrix (i k : I) :
    ∑ j, F.colorDim j * F.fusionMatrix i j k = F.colorDim i * F.colorDim k := by
  have h := F.fusionMatrix_mul_hopfLinkMatrix_apply (F.dual i) k F.unitColor
  rw [Matrix.mul_apply] at h
  simpa only [← F.fusionMatrix_dual i, F.hopfLinkMatrix_unitColor_right, F.hopfScalar_unitColor,
    F.colorDim_dual, mul_comm (F.fusionMatrix i _ _)] using h

/-- The dimension-weighted row of the Hopf matrix detects the tensor unit. -/
theorem sum_colorDim_hopfLinkMatrix (r : I) :
    ∑ j, F.colorDim j * F.hopfLinkMatrix j r =
      if r = F.unitColor then F.globalDimension else 0 := by
  let v := ∑ j, F.colorDim j * F.hopfLinkMatrix j r
  by_cases hr : r = F.unitColor
  · subst r
    simp only [ite_true, F.hopfLinkMatrix_unitColor_right, TuraevColors.globalDimension, sq]
  rw [ite_eq_right hr]
  have eigen (i : I) : F.hopfScalar (F.obj i) r * v = F.colorDim i * v := by
    calc
      _ = ∑ j, F.colorDim j * (F.fusionMatrix i * F.hopfLinkMatrix) j r := by
        rw [Finset.mul_sum]
        simp only [F.fusionMatrix_mul_hopfLinkMatrix_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k, (∑ j, F.colorDim j * F.fusionMatrix i j k) * F.hopfLinkMatrix k r := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = _ := by simp only [F.sum_colorDim_fusionMatrix, v, Finset.mul_sum, mul_assoc]
  have col (i : I) : F.hopfLinkMatrix i r * v =
      F.hopfLinkMatrix i F.unitColor * (F.colorDim r * v) := by
    rw [F.hopfLinkMatrix_unitColor_right, F.hopfLinkMatrix_eq_hopfScalar_mul]
    linear_combination F.colorDim r * eigen i
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    congrArg (F.hopfLinkMatrix⁻¹ r i * ·) (col i)
  simp only [← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply,
    Matrix.nonsing_inv_mul _ F.nondegenerate, Matrix.one_apply_eq, Matrix.one_apply_ne hr,
    one_mul, zero_mul] at h
  exact h

/-- Turaev II.3.8.a, obtained by closing the fusion character at the unit color. -/
theorem hopfLinkMatrix_sq :
    F.hopfLinkMatrix ^ 2 = F.globalDimension • F.dualityMatrix := by
  ext i k
  rw [sq, Matrix.mul_apply]
  calc
    _ = ∑ r, (F.fusionMatrix i * F.hopfLinkMatrix) k r * F.colorDim r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [F.fusionMatrix_mul_hopfLinkMatrix_apply, F.hopfLinkMatrix_symm r k,
        F.hopfLinkMatrix_eq_hopfScalar_mul i r]
      ring
    _ = ∑ j, F.fusionMatrix i k j * (∑ r, F.colorDim r * F.hopfLinkMatrix r j) := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl fun r _ ↦ by rw [F.hopfLinkMatrix_symm r j]; ring
    _ = _ := by
      simp only [F.sum_colorDim_hopfLinkMatrix, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, F.fusionMatrix_dual i k F.unitColor,
        F.fusionMatrix_unitColor_right, Matrix.one_apply, TuraevColors.dualityMatrix,
        Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, mul_ite, mul_zero]

theorem isUnit_globalDimension : IsUnit F.globalDimension := by
  let : Nonempty I := ⟨F.unitColor⟩
  have h := congrArg Matrix.det F.hopfLinkMatrix_sq
  rw [Matrix.det_pow, Matrix.det_smul] at h
  have hu := h ▸ F.nondegenerate.pow 2
  exact (isUnit_pow_iff Fintype.card_ne_zero).mp (isUnit_of_mul_isUnit_left hu)

theorem isUnit_rank (rank : F.RankChoice) : IsUnit rank.D :=
  (isUnit_pow_iff two_ne_zero).mp (rank.sq.symm ▸ F.isUnit_globalDimension)

end ModularCategory

end Turaev94
