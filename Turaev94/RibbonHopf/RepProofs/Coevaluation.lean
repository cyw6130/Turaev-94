/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Representation
public import Turaev94.RibbonCategories.Basic

/-!
# Coevaluation for finite projective Hopf modules
-/

@[expose] public section

namespace Turaev94.FiniteProjectiveRep

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

noncomputable section

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

variable (X : FiniteProjectiveRep K A)

/-- Identify a vector-covector tensor with its finite projective endomorphism. -/
def kernelEquiv : Tensor K A X (Dual K A X) ≃ₗ[K] Module.End K X :=
  (tensorEquiv K A X (Dual K A X)).trans <|
    (TensorProduct.comm K X (Dual K A X)).trans <|
    (TensorProduct.congr (dualEquiv K A X) (LinearEquiv.refl K X)).trans <|
    dualTensorHomEquiv K X X

@[simp] theorem kernelEquiv_tmul (x : X) (φ : Dual K A X) (y : X) :
    kernelEquiv X (tmul K A x φ) y = dualEquiv K A X φ y • x := by
  simp [kernelEquiv]

/-- The tensor corresponding to the identity, independent of a dual basis. -/
def coevaluationTensor : Tensor K A X (Dual K A X) := (kernelEquiv X).symm LinearMap.id

@[simp] theorem kernelEquiv_coevaluationTensor :
    kernelEquiv X (coevaluationTensor X) = LinearMap.id := (kernelEquiv X).apply_symm_apply _

private theorem kernel_pair_action (a b : A) (z : Tensor K A X (Dual K A X)) (y : X) :
    kernelEquiv X ((tensorEquiv K A X (Dual K A X)).symm
      (tensorPairAction K A X (Dual K A X) (a ⊗ₜ[K] b) (tensorEquiv K A X (Dual K A X) z))) y =
        a • kernelEquiv X z (HopfAlgebra.antipode K b • y) := by
  induction z using Tensor.inductionOn with
  | htmul x φ => simp [smul_comm a]
  | hadd z w hz hw => simp only [map_add, LinearMap.add_apply, smul_add, hz, hw]

theorem smul_coevaluationTensor (a : A) :
    a • coevaluationTensor X = Coalgebra.counit (R := K) a • coevaluationTensor X := by
  apply (kernelEquiv X).injective
  ext y
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := K) a)
  have ha := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := K) a
  rw [hs] at ha
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at ha
  have hΔ : a • coevaluationTensor X = (tensorEquiv K A X (Dual K A X)).symm
      (tensorPairAction K A X (Dual K A X) (Coalgebra.comul a)
        (tensorEquiv K A X (Dual K A X) (coevaluationTensor X))) := by
    apply (tensorEquiv K A X (Dual K A X)).injective
    simp [tensorAction_apply]
  rw [hΔ, hs]
  simp only [map_sum, LinearMap.sum_apply, kernel_pair_action, kernelEquiv_coevaluationTensor,
    LinearMap.id_apply, map_smul, LinearMap.smul_apply, ← mul_smul, ← Finset.sum_smul,
    ha, IsScalarTower.algebraMap_smul]

/-- The equivariant cup of the contragredient representation. -/
def coevaluationMap : Trivial K A →ₗ[A] Tensor K A X (Dual K A X) where
  toFun r := trivialEquiv K A r • coevaluationTensor X
  map_add' r s := by rw [map_add, add_smul]
  map_smul' a r := by
    simp only [RingHom.id_apply, trivialEquiv_smul, mul_smul, smul_comm a, smul_coevaluationTensor,
      smul_comm (Coalgebra.counit (R := K) a)]

theorem coevaluationMap_eq_sum {s : Finset (X × Dual K A X)}
    (hs : coevaluationTensor X = ∑ i ∈ s, tmul K A i.1 i.2) (r : Trivial K A) :
    coevaluationMap X r = ∑ i ∈ s, tmul K A (trivialEquiv K A r • i.1) i.2 := by
  change trivialEquiv K A r • coevaluationTensor X = _
  rw [hs, Finset.smul_sum]
  simp only [BialgebraModule.smul_tmul']

theorem exists_coevaluation_sum :
    ∃ s : Finset (X × Dual K A X), coevaluationTensor X = ∑ i ∈ s, tmul K A i.1 i.2 := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (tensorEquiv K A X (Dual K A X) (coevaluationTensor X))
  exact ⟨s, by simpa using congrArg (tensorEquiv K A X (Dual K A X)).symm hs⟩

theorem sum_dual_apply_smul {s : Finset (X × Dual K A X)}
    (hs : coevaluationTensor X = ∑ i ∈ s, tmul K A i.1 i.2) (x : X) :
    ∑ i ∈ s, dualEquiv K A X i.2 x • i.1 = x := by
  simpa using congrArg (fun z => kernelEquiv X z x) hs.symm

end

end Turaev94.FiniteProjectiveRep
