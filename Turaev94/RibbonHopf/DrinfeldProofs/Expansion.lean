/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Basic

/-!
# Finite expansions of the universal R-matrix

The two coproduct identities and the inverse of the second one are stated on
finite decompositions, so linear contractions can be applied directly.
-/

@[expose] public section

namespace Turaev94.QuasitriangularHopfAlgebra

open scoped TensorProduct
open TensorProduct TensorLeg

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]
variable (Q : QuasitriangularHopfAlgebra K A) {s : Finset (A × A)}

theorem sum_comul_left_rMatrix
    (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2) :
    ∑ i ∈ s, Coalgebra.comul i.1 ⊗ₜ[K] i.2 =
      ∑ i ∈ s, ∑ j ∈ s, (i.1 ⊗ₜ[K] j.1) ⊗ₜ[K] (i.2 * j.2) := by
  have h := congrArg (TensorProduct.assoc K A A A).symm Q.comul_left
  rw [Finset.sum_comm (s := s) (t := s)]
  simpa [hs, leg13, leg23, tmul_sum, Finset.sum_mul, Finset.mul_sum] using h

theorem sum_comul_right_rMatrix
    (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2) :
    ∑ i ∈ s, i.1 ⊗ₜ[K] Coalgebra.comul i.2 =
      ∑ i ∈ s, ∑ j ∈ s, (i.1 * j.1) ⊗ₜ[K] (j.2 ⊗ₜ[K] i.2) := by
  rw [Finset.sum_comm (s := s) (t := s)]
  simpa [hs, leg13, leg12, Finset.sum_mul, Finset.mul_sum] using Q.comul_right

theorem sum_comul_right_rMatrix_inv
    (hs : Q.rMatrix.inv = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2) :
    ∑ i ∈ s, i.1 ⊗ₜ[K] Coalgebra.comul i.2 =
      ∑ i ∈ s, ∑ j ∈ s, (i.1 * j.1) ⊗ₜ[K] (i.2 ⊗ₜ[K] j.2) := by
  let Δ := Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.comulAlgHom K A)
  let l₁₂ := Algebra.TensorProduct.map (AlgHom.id K A)
    (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A)
  let l₁₃ := Algebra.TensorProduct.map (AlgHom.id K A)
    (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A)
  have h : Units.map Δ.toMonoidHom Q.rMatrix =
      Units.map l₁₃.toMonoidHom Q.rMatrix * Units.map l₁₂.toMonoidHom Q.rMatrix :=
    Units.ext Q.comul_right
  have hi := congrArg (fun v : (A ⊗[K] (A ⊗[K] A))ˣ => v.inv) h
  change Δ Q.rMatrix.inv = l₁₂ Q.rMatrix.inv * l₁₃ Q.rMatrix.inv at hi
  rw [hs] at hi
  rw [Finset.sum_comm (s := s) (t := s)]
  simpa [Δ, l₁₂, l₁₃, Finset.sum_mul, Finset.mul_sum] using hi

theorem drinfeldElement_eq_sum (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2) :
    Q.drinfeldElement = ∑ i ∈ s, HopfAlgebra.antipode K i.2 * i.1 := by
  simp [drinfeldElement, TensorLeg.flip, hs]

end Turaev94.QuasitriangularHopfAlgebra
