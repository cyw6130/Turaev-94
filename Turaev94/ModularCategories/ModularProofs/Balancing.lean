/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.ModularProofs.Orthogonality
import Turaev94.ModularCategories.MultiplicityProofs.DimensionVector

/-!
# The balancing equation and the two Gauss sums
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

private theorem twist_smul_id (i : I) :
    (F.twistUnit i).val • 𝟙 (F.obj i) = BalancedCategory.twist.hom.app (F.obj i) :=
  congrArg End.asHom (F.algebraMap_twistUnit i)

theorem twistUnit_unitColor : F.twistUnit F.unitColor = 1 := by
  apply Units.ext
  apply (F.schur F.unitColor).injective
  rw [F.algebraMap_twistUnit, Units.val_one, map_one, F.unit_eq,
    BalancedCategory.twist_hom_app_unit]
  rfl

private theorem trace_twist_tensor (i j : I) :
    F.scalarTrace (BalancedCategory.twist.hom.app (F.obj i ⊗ F.obj j)) =
      (F.twistUnit i).val * (F.twistUnit j).val * F.hopfLinkMatrix i j := by
  rw [BalancedCategory.twist_tensor, ← F.twist_smul_id, ← F.twist_smul_id, tensorHom_def]
  simp only [Functor.id_obj, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, F.scalarTrace_smul]
  unfold TuraevColors.hopfLinkMatrix
  ring

/-- Taking the trace of the tensor twist in a color resolution gives the balancing equation. -/
theorem twist_mul_hopfLinkMatrix (i j : I) :
    (F.twistUnit i).val * (F.twistUnit j).val * F.hopfLinkMatrix i j =
      ∑ k, F.fusionMatrix i j k * ((F.twistUnit k).val * F.colorDim k) := by
  let X := F.obj i ⊗ F.obj j
  let E := F.toSemisimpleCategory
  obtain ⟨n, s, g, f, h⟩ := F.dominates X
  let θ (Y : C) := BalancedCategory.twist.hom.app Y
  have ht (q : Fin n) : F.scalarTrace ((g q ≫ f q) ≫ θ X) =
      F.schurScalar (s q) (f q ≫ g q) * ((F.twistUnit (s q)).val * F.colorDim (s q)) := by
    have nat : f q ≫ θ X = θ _ ≫ f q := BalancedCategory.twist.hom.naturality (f q)
    rw [Category.assoc, nat, F.scalarTrace_comp_comm]
    change F.scalarTrace ((BalancedCategory.twist.hom.app _ ≫ f q) ≫ g q) = _
    rw [← F.twist_smul_id]
    change F.scalarTrace ((((F.twistUnit (s q)).val • 𝟙 _) ≫ f q) ≫ g q) = _
    simp only [Linear.smul_comp, Category.id_comp, F.scalarTrace_smul,
      F.scalarTrace_eq_schurScalar_mul]
    ring
  rw [← F.trace_twist_tensor]
  change F.scalarTrace (θ X) = ∑ k, E.dimensionVector X k * ((F.twistUnit k).val * F.colorDim k)
  calc
    _ = ∑ q, F.scalarTrace ((g q ≫ f q) ≫ θ X) := by
      rw [← F.scalarTrace_sum, ← Preadditive.sum_comp, h, Category.id_comp]
    _ = (E.dimensionVector X).sum (fun k a ↦ a * ((F.twistUnit k).val * F.colorDim k)) := by
      change _ = Finsupp.linearCombination K (fun k ↦ (F.twistUnit k).val * F.colorDim k) _
      rw [E.dimensionVector_eq_sum_single s g f h, map_sum]
      simp only [ht, Finsupp.linearCombination_single, smul_eq_mul]
      rfl
    _ = _ := Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _

theorem sum_twist_colorDim_hopfLinkMatrix (j : I) :
    ∑ i, ((F.twistUnit i).val * F.colorDim i) * F.hopfLinkMatrix i j =
      (F.twistUnit j).inv * (F.colorDim j * F.framedUnknotSum 1) := by
  apply (F.twistUnit j).isUnit.mul_right_inj.mp
  rw [← mul_assoc, Units.val_inv, one_mul, Finset.mul_sum]
  calc
    _ = ∑ i, F.colorDim i * ((F.twistUnit j).val * (F.twistUnit i).val *
        F.hopfLinkMatrix j i) := by
      exact Finset.sum_congr rfl fun i _ ↦ by rw [F.hopfLinkMatrix_symm i j]; ring
    _ = ∑ k, (∑ i, F.colorDim i * F.fusionMatrix j i k) * ((F.twistUnit k).val * F.colorDim k) := by
      simp only [F.twist_mul_hopfLinkMatrix, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [F.sum_colorDim_fusionMatrix, TuraevColors.framedUnknotSum, zpow_one,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The product of the positive and negative Gauss sums is the global dimension. -/
theorem framedUnknotSum_mul_anomaly : F.framedUnknotSum 1 * F.anomaly = F.globalDimension := by
  calc
    _ = ∑ j, F.colorDim j * ((F.twistUnit j).inv * (F.colorDim j * F.framedUnknotSum 1)) := by
      change F.framedUnknotSum 1 * (∑ j, (↑(F.twistUnit j ^ (-1 : ℤ)) : K) * F.colorDim j ^ 2) = _
      simp only [zpow_neg_one]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by change _ * ((F.twistUnit j).inv * _) = _; ring
    _ = ∑ i, ((F.twistUnit i).val * F.colorDim i) *
        (∑ j, F.colorDim j * F.hopfLinkMatrix j i) := by
      simp only [← F.sum_twist_colorDim_hopfLinkMatrix, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j _ ↦ by rw [F.hopfLinkMatrix_symm i j]; ring
    _ = _ := by simp [F.sum_colorDim_hopfLinkMatrix, mul_ite, F.twistUnit_unitColor]

theorem isUnit_anomaly : IsUnit F.anomaly :=
  isUnit_of_mul_isUnit_right (F.framedUnknotSum_mul_anomaly.symm ▸ F.isUnit_globalDimension)

end ModularCategory

end Turaev94
