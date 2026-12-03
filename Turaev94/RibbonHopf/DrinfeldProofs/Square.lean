/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.DrinfeldProofs.Antipode
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The Drinfeld element intertwines the identity and the square of the antipode

The tensor algebra acts on the right by sending a pure tensor to left
multiplication by its antipoded second leg and right multiplication by its first leg.
-/

@[expose] public section

namespace Turaev94.QuasitriangularHopfAlgebra

open scoped TensorProduct
open TensorProduct HopfAlgebra Coalgebra

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

/-- Evaluate a tensor on either side of an algebra element. -/
def antipodeAction (z : A) : A ⊗[K] A →ₗ[K] A :=
  TensorProduct.lift <| by
    apply LinearMap.mk₂ K (fun a b : A => antipode K b * z * a) <;>
      intros <;> simp [mul_add, add_mul]

@[simp] theorem antipodeAction_tmul (z a b : A) :
    antipodeAction (K := K) z (a ⊗ₜ[K] b) = antipode K b * z * a := rfl

theorem antipodeAction_mul (z : A) (x y : A ⊗[K] A) :
    antipodeAction z (x * y) = antipodeAction (antipodeAction z x) y := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset x
  obtain ⟨t, rfl⟩ := TensorProduct.exists_finset y
  rw [Finset.mul_sum]
  simp [Finset.sum_mul, Finset.mul_sum, antipode_mul_antidistrib, mul_assoc]

variable (Q : QuasitriangularHopfAlgebra K A)

theorem antipodeAction_one_rMatrix : antipodeAction (1 : A) Q.rMatrix.val = Q.drinfeldElement := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.val
  rw [Q.drinfeldElement_eq_sum hs, hs]
  simp

private theorem antipodeAction_drinfeldElement_comul (a : A) :
    antipodeAction (K := K) Q.drinfeldElement (comul a) =
      counit (R := K) a • Q.drinfeldElement := by
  have h := congrArg (antipodeAction (K := K) (1 : A)) (Q.intertwine a)
  rw [antipodeAction_mul, antipodeAction_mul, Q.antipodeAction_one_rMatrix] at h
  have hf : antipodeAction 1 (TensorLeg.flip K A (comul a)) = counit (R := K) a • 1 := by
    simpa [TensorLeg.flip, ← (ℛ K a).eq] using sum_antipode_mul_eq_smul (ℛ K a)
  rw [h, hf, ← Q.antipodeAction_one_rMatrix]
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.val
  simp [hs, Finset.smul_sum]

/-- Multiplication by the Drinfeld element intertwines the identity with the double antipode. -/
theorem drinfeldElement_mul (a : A) :
    Q.drinfeldElement * a = antipode K (antipode K a) * Q.drinfeldElement := by
  let u := Q.drinfeldElement
  let S := antipode K (A := A)
  let f : (A ⊗[K] A) ⊗[K] A →ₗ[K] A := TensorProduct.lift <| by
    apply LinearMap.mk₂ K (fun t c => S (S c) * antipodeAction u t) <;>
      intros <;> simp [add_mul, mul_add]
  let g : A ⊗[K] A →ₗ[K] A := S ∘ₗ LinearMap.mul' K A ∘ₗ S.lTensor A
  let f' : A ⊗[K] (A ⊗[K] A) →ₗ[K] A := TensorProduct.lift <| by
    apply LinearMap.mk₂ K (fun x t => g t * u * x) <;>
      intros <;> simp [add_mul, mul_add]
  have hfg : f' ∘ₗ (TensorProduct.assoc K A A A).toLinearMap = f := by
    ext a b c
    change S (b * S c) * u * a = S (S c) * (S b * u * a)
    simp only [S, antipode_mul_antidistrib, mul_assoc]
  have hg (x : A) : g (comul x) = counit (R := K) x • 1 := by
    simp [g, S, Algebra.algebraMap_eq_smul_one]
  have h := congrArg f' (coassoc_apply (R := K) a)
  change (f' ∘ₗ (TensorProduct.assoc K A A A).toLinearMap) _ = _ at h
  rw [hfg, ← (ℛ K a).eq] at h
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at h
  change (∑ i ∈ (ℛ K a).index, S (S ((ℛ K a).right i)) *
    antipodeAction u (comul ((ℛ K a).left i))) =
    ∑ i ∈ (ℛ K a).index, g (comul ((ℛ K a).right i)) * u * (ℛ K a).left i at h
  simp only [u, Q.antipodeAction_drinfeldElement_comul, hg, mul_smul_comm, smul_mul_assoc,
    one_mul] at h
  have hc : ∑ i ∈ (ℛ K a).index, counit (R := K) ((ℛ K a).right i) • (ℛ K a).left i = a := by
    simpa only [map_sum, rid_tmul, one_smul] using
      congrArg (TensorProduct.rid K A) (sum_tmul_counit_eq (ℛ K a))
  conv_rhs at h => simp only [← mul_smul_comm, ← Finset.mul_sum, hc]
  conv_lhs at h => simp only [← smul_mul_assoc, ← Finset.sum_mul, ← map_smul, ← map_sum,
    sum_counit_smul]
  exact h.symm

end Turaev94.QuasitriangularHopfAlgebra
