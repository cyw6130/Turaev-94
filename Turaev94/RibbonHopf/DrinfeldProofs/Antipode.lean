/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.DrinfeldProofs.Expansion

/-!
# Antipode identities for the universal R-matrix

Contract the first coproduct against the counit and then against the antipode.
The same argument on the flipped inverse gives the identity in the other leg.
-/

@[expose] public section

namespace Turaev94.QuasitriangularHopfAlgebra

open scoped TensorProduct
open TensorProduct HopfAlgebra

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

private theorem sum_antipode_tmul_of_comul {ι : Type*} (s : Finset ι) (a b : ι → A)
    (r : (A ⊗[K] A)ˣ) (hr : r.val = ∑ i ∈ s, a i ⊗ₜ[K] b i)
    (hΔ : ∑ i ∈ s, Coalgebra.comul (a i) ⊗ₜ[K] b i =
      ∑ i ∈ s, ∑ j ∈ s, (a i ⊗ₜ[K] a j) ⊗ₜ[K] (b i * b j)) :
    ∑ i ∈ s, antipode K (a i) ⊗ₜ[K] b i = r.inv := by
  let ε := Coalgebra.counit (R := K) (A := A)
  let e := (TensorProduct.lid K A).toLinearMap ∘ₗ ε.rTensor A
  have he (x : A) : e (Coalgebra.comul x) = x := by simp [e, ε]
  have h₁ := congrArg (e.rTensor A) hΔ
  simp only [map_sum, LinearMap.rTensor_tmul, he] at h₁
  let z := ∑ i ∈ s, ε (a i) • b i
  have hz : (1 : A) ⊗ₜ[K] z = 1 := by
    apply r.isUnit.mul_left_inj.mp
    rw [one_mul, hr]
    dsimp only [z]
    rw [tmul_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_mul_assoc]
    simpa [e, smul_tmul', tmul_smul] using h₁.symm
  have h₂ := congrArg (((LinearMap.mul' K A) ∘ₗ (antipode K).rTensor A).rTensor A) hΔ
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    mul_antipode_rTensor_comul_apply, LinearMap.mul'_apply] at h₂
  have hprod : (∑ i ∈ s, antipode K (a i) ⊗ₜ[K] b i) * r.val = 1 := by
    rw [hr, Finset.sum_mul]
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, ← h₂]
    simpa [z, tmul_sum, tmul_smul, Algebra.algebraMap_eq_smul_one, smul_tmul'] using hz
  exact left_inv_eq_right_inv hprod r.val_inv

variable (Q : QuasitriangularHopfAlgebra K A)

/-- Applying the antipode in the first leg inverts the universal R-matrix. -/
theorem rTensor_antipode_rMatrix :
    (antipode K).rTensor A Q.rMatrix.val = Q.rMatrix.inv := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.val
  have h := sum_antipode_tmul_of_comul s Prod.fst Prod.snd Q.rMatrix hs
    (Q.sum_comul_left_rMatrix hs)
  simpa only [hs, map_sum, LinearMap.rTensor_tmul] using! h

/-- Applying the antipode in the second leg recovers R from its inverse. -/
theorem lTensor_antipode_rMatrix_inv :
    (antipode K).lTensor A Q.rMatrix.inv = Q.rMatrix.val := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.inv
  let τ := Algebra.TensorProduct.comm K A A
  let r := Units.map τ.toAlgHom.toMonoidHom Q.rMatrix⁻¹
  have hr : r.val = ∑ i ∈ s, i.2 ⊗ₜ[K] i.1 := by
    change τ Q.rMatrix.inv = _
    rw [hs]
    simp [τ]
  have hΔ := congrArg (TensorProduct.comm K A (A ⊗[K] A)) (Q.sum_comul_right_rMatrix_inv hs)
  simp only [map_sum, comm_tmul] at hΔ
  have h := sum_antipode_tmul_of_comul s Prod.snd Prod.fst r hr hΔ
  change _ = τ Q.rMatrix.val at h
  have h' := congrArg τ.symm h
  rw [hs]
  simpa [τ] using h'

/-- The two antipodes together fix the R-matrix. -/
theorem map_antipode_rMatrix :
    TensorProduct.map (antipode K) (antipode K) Q.rMatrix.val = Q.rMatrix.val := by
  have h (t : A ⊗[K] A) : TensorProduct.map (antipode K) (antipode K) t =
      (antipode K).lTensor A ((antipode K).rTensor A t) := by
    induction t using TensorProduct.inductionOn with
    | tmul => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, Q.rTensor_antipode_rMatrix, Q.lTensor_antipode_rMatrix_inv]

end Turaev94.QuasitriangularHopfAlgebra
