/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.ModularProofs.Orthogonality
import Turaev94.ModularCategories.MultiplicityProofs.DimensionVector

/-!
# Closing a natural operator on a Kirby-colored cable

Resolve the tensor product of two simple colors before closing the cable.
The dimension-weighted sum over its variable color absorbs the fixed simple
color with coefficient its quantum dimension.
-/

@[expose] public section

namespace Turaev94.ModularCategory

open CategoryTheory MonoidalCategory TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C]
  [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
  (F : ModularCategory K C I)

/-- A natural endomorphism of the identity can be closed after resolving a
tensor product into its simple-color multiplicities. -/
theorem scalarTrace_tensor_eq_sum_fusionMatrix (T : 𝟭 C ⟶ 𝟭 C) (i j : I) :
    F.scalarTrace (T.app (F.obj i ⊗ F.obj j)) =
      ∑ k, F.fusionMatrix i j k * F.scalarTrace (T.app (F.obj k)) := by
  let X := F.obj i ⊗ F.obj j
  let E := F.toSemisimpleCategory
  obtain ⟨n,s,g,f,h⟩ := F.dominates X
  have ht (q : Fin n) : F.scalarTrace ((g q ≫ f q) ≫ T.app X) =
      F.schurScalar (s q) (f q ≫ g q) * F.scalarTrace (T.app (F.obj (s q))) := by
    have nat : f q ≫ T.app X = T.app _ ≫ f q := T.naturality (f q)
    rw [Category.assoc,nat,F.scalarTrace_comp_comm]
    change F.scalarTrace ((T.app _ ≫ f q) ≫ g q) = _
    obtain ⟨a,ha⟩ := (F.schurScalar (s q)).symm.surjective (f q ≫ g q)
    rw [F.schurScalar_symm_apply] at ha
    rw [Category.assoc,← ha,F.schurScalar_smul_id,Linear.comp_smul,F.scalarTrace_smul]
    congr 2
    exact Category.comp_id (T.app (F.obj (s q)) : F.obj (s q) ⟶ F.obj (s q))
  change F.scalarTrace (T.app X) = ∑ k, E.dimensionVector X k * F.scalarTrace (T.app (F.obj k))
  calc
    _ = ∑ q, F.scalarTrace ((g q ≫ f q) ≫ T.app X) := by
      rw [← F.scalarTrace_sum,← Preadditive.sum_comp,h,Category.id_comp]
    _ = (E.dimensionVector X).sum (fun k a ↦ a * F.scalarTrace (T.app (F.obj k))) := by
      change _ = Finsupp.linearCombination K (fun k ↦ F.scalarTrace (T.app (F.obj k))) _
      rw [E.dimensionVector_eq_sum_single s g f h,map_sum]
      simp only [ht,Finsupp.linearCombination_single,smul_eq_mul]
      rfl
    _ = _ := Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _

/-- Tensoring a Kirby-colored component with a fixed color multiplies its
weighted trace by the dimension of that color, for every natural operator. -/
theorem sum_colorDim_scalarTrace_tensor (T : 𝟭 C ⟶ 𝟭 C) (i : I) :
    ∑ j, F.colorDim j * F.scalarTrace (T.app (F.obj i ⊗ F.obj j)) =
      F.colorDim i * ∑ k, F.colorDim k * F.scalarTrace (T.app (F.obj k)) := by
  calc
    _ = ∑ k, (∑ j, F.colorDim j * F.fusionMatrix i j k) * F.scalarTrace (T.app (F.obj k)) := by
      simp only [F.scalarTrace_tensor_eq_sum_fusionMatrix,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by simp only [F.sum_colorDim_fusionMatrix,Finset.mul_sum,mul_assoc]

end Turaev94.ModularCategory
