/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.DrinfeldProofs.Square
import TauCeti.Algebra.HopfAlgebra.Antipode
import Turaev94.RibbonHopf.DrinfeldProofs.YangBaxter

/-!
# Coproduct of the Drinfeld element

Expand the second tensor leg, then contract the two first-leg coproducts
in succession. Recombining the second legs leaves a single inverse R-matrix
between the opposite coproduct and the Drinfeld element.
-/

@[expose] public section

namespace Turaev94.QuasitriangularHopfAlgebra

open scoped TensorProduct
open TensorProduct HopfAlgebra Coalgebra

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]
variable (Q : QuasitriangularHopfAlgebra K A) {s : Finset (A × A)}

/-- The antipode in the first leg of the antipode-invariant tensor gives its inverse. -/
private theorem sum_double_antipode_tmul
    (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2) :
    ∑ i ∈ s, antipode K (antipode K i.1) ⊗ₜ[K] antipode K i.2 = Q.rMatrix.inv := by
  have h := congrArg ((antipode K).rTensor A) Q.map_antipode_rMatrix
  rw [Q.rTensor_antipode_rMatrix] at h
  simpa [hs] using h

private theorem sum_tmul_mul_comul_left
    (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2) (z : A) :
    ∑ i ∈ s, (antipode K i.2 ⊗ₜ[K] z) * comul i.1 =
      ∑ i ∈ s, (antipode K i.2 * Q.drinfeldElement) ⊗ₜ[K] (z * i.1) := by
  let f : (A ⊗[K] A) ⊗[K] A →ₗ[K] A ⊗[K] A := TensorProduct.lift <| by
    apply LinearMap.mk₂ K (fun t b => (antipode K b ⊗ₜ[K] z) * t) <;>
      intros <;> simp [mul_add, add_mul, add_tmul, ← smul_tmul']
  have h := congrArg f (Q.sum_comul_left_rMatrix hs)
  simp only [map_sum, f, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib] at h
  rw [h, Finset.sum_comm]
  simp only [Q.drinfeldElement_eq_sum hs, Finset.mul_sum, sum_tmul, mul_assoc]

private theorem sum_tmul_mul_comul_right
    (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2) (x y : A) :
    ∑ i ∈ s, ((x * Q.drinfeldElement) ⊗ₜ[K] (antipode K i.2 * y)) * comul i.1 =
      ∑ i ∈ s, (x ⊗ₜ[K] antipode K i.2) * Q.rMatrix.inv *
        (Q.drinfeldElement ⊗ₜ[K] (y * i.1)) := by
  let f : (A ⊗[K] A) ⊗[K] A →ₗ[K] A ⊗[K] A := TensorProduct.lift <| by
    apply LinearMap.mk₂ K (fun t b =>
      ((x * Q.drinfeldElement) ⊗ₜ[K] (antipode K b * y)) * t) <;>
      intros <;> simp [mul_add, add_mul, tmul_add]
  have h := congrArg f (Q.sum_comul_left_rMatrix hs)
  simp only [map_sum, f, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib] at h
  rw [h, Finset.sum_comm, ← Q.sum_double_antipode_tmul hs]
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc,
    Q.drinfeldElement_mul]

private theorem sum_comul_antipode {B : Type*} [AddCommGroup B] [Module K B]
    (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2)
    (f : A →ₗ[K] (A ⊗[K] A) →ₗ[K] B) :
    ∑ i ∈ s, f i.1 (comul (antipode K i.2)) =
      ∑ i ∈ s, ∑ j ∈ s, f (i.1 * j.1) (antipode K i.2 ⊗ₜ[K] antipode K j.2) := by
  let rev := TensorProduct.map (antipode K) (antipode K) ∘ₗ
    (TensorProduct.comm K A A).toLinearMap
  let g := TensorProduct.lift (f.compl₁₂ LinearMap.id rev)
  have h := congrArg g (Q.sum_comul_right_rMatrix hs)
  simpa [g, rev, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply] using h

private theorem comul_drinfeldElement_eq_sum
    (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2) :
    comul Q.drinfeldElement = ∑ i ∈ s, comul (antipode K i.2) * Q.rMatrix.inv *
      (Q.drinfeldElement ⊗ₜ[K] i.1) := by
  let u := Q.drinfeldElement
  let S := antipode K (A := A)
  let f : A →ₗ[K] (A ⊗[K] A) →ₗ[K] A ⊗[K] A := by
    apply LinearMap.mk₂ K (fun a t => t * comul a) <;> intros <;> simp [mul_add, add_mul]
  let g : A →ₗ[K] (A ⊗[K] A) →ₗ[K] A ⊗[K] A := by
    apply LinearMap.mk₂ K (fun a t => t * Q.rMatrix.inv * (u ⊗ₜ[K] a)) <;>
      intros <;> simp [mul_add, add_mul, tmul_add]
  have hf := Q.sum_comul_antipode hs f
  have hg := Q.sum_comul_antipode hs g
  simp only [f, LinearMap.mk₂_apply, Bialgebra.comul_mul] at hf
  simp only [g, LinearMap.mk₂_apply] at hg
  calc
    comul Q.drinfeldElement = ∑ i ∈ s, comul (S i.2) * comul i.1 := by
      simp [Q.drinfeldElement_eq_sum hs, S]
    _ = ∑ j ∈ s, (∑ i ∈ s, (S i.2 ⊗ₜ[K] S j.2) * comul i.1) * comul j.1 := by
      rw [hf, Finset.sum_comm]
      simp only [Finset.sum_mul, mul_assoc, S]
    _ = ∑ i ∈ s, ∑ j ∈ s, ((S i.2 * u) ⊗ₜ[K] (S j.2 * i.1)) * comul j.1 := by
      dsimp only [S, u]
      simp_rw [Q.sum_tmul_mul_comul_left hs, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      dsimp only [S, u]
      simp_rw [Q.sum_tmul_mul_comul_right hs]
      exact hg.symm

private theorem rMatrix_mul_comul_drinfeldElement
    (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2) :
    Q.rMatrix.val * comul Q.drinfeldElement =
      TensorLeg.flip K A Q.rMatrix.inv * (Q.drinfeldElement ⊗ₜ[K] Q.drinfeldElement) := by
  let u := Q.drinfeldElement
  let S := antipode K (A := A)
  let τ := TensorProduct.comm K A A
  let f : A →ₗ[K] (A ⊗[K] A) →ₗ[K] A ⊗[K] A := by
    apply LinearMap.mk₂ K (fun a t => τ t * (u ⊗ₜ[K] a)) <;>
      intros <;> simp [mul_add, add_mul, tmul_add]
  have h := Q.sum_comul_antipode hs f
  simp only [f, LinearMap.mk₂_apply, τ, comm_tmul, Algebra.TensorProduct.tmul_mul_tmul] at h
  have hinter (a : A) : Q.rMatrix.val * (comul a * Q.rMatrix.inv) = τ (comul a) := by
    rw [← mul_assoc, Q.intertwine, mul_assoc, Q.rMatrix.val_inv, mul_one]
    rfl
  calc
    Q.rMatrix.val * comul u = ∑ i ∈ s, τ (comul (S i.2)) * (u ⊗ₜ[K] i.1) := by
      rw [Q.comul_drinfeldElement_eq_sum hs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, hinter]
    _ = ∑ j ∈ s, (S j.2 * u) ⊗ₜ[K] (u * j.1) := by
      rw [h, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← tmul_sum]
      congr 1
      simp only [u, Q.drinfeldElement_eq_sum hs, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [← Q.sum_double_antipode_tmul hs]
      simp only [TensorLeg.flip, map_sum, comm_tmul, Finset.sum_mul,
        Algebra.TensorProduct.tmul_mul_tmul, u, S, Q.drinfeldElement_mul]

/-- Turaev XI.2.2, in the form with the monodromy on the right. -/
theorem comul_drinfeldElement_mul_monodromy :
    comul Q.drinfeldElement * (TensorLeg.flip K A Q.rMatrix.val * Q.rMatrix.val) =
      Q.drinfeldElement ⊗ₜ[K] Q.drinfeldElement := by
  let τ := Algebra.TensorProduct.comm K A A
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.val
  rw [(Q.comul_commute_monodromy _).eq, mul_assoc, Q.rMatrix_mul_comul_drinfeldElement hs,
    ← mul_assoc]
  change τ Q.rMatrix.val * τ Q.rMatrix.inv * _ = _
  rw [← map_mul, Q.rMatrix.val_inv, map_one, one_mul]

end Turaev94.QuasitriangularHopfAlgebra
