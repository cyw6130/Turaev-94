/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.DrinfeldProofs.Square
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The Drinfeld element is a unit

The inverse R-matrix acts on the Drinfeld element to give one. Intertwining
with the double antipode turns this action into multiplication by a left
inverse. Applying the double antipode gives the other inverse identity.
-/

@[expose] public section

namespace Turaev94.QuasitriangularHopfAlgebra

open scoped TensorProduct
open TensorProduct HopfAlgebra

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]
variable (Q : QuasitriangularHopfAlgebra K A)

theorem antipode_antipode_drinfeldElement :
    antipode K (antipode K Q.drinfeldElement) = Q.drinfeldElement := by
  let S := antipode K (A := A)
  let D := TensorProduct.map S S
  have hd : D (D Q.rMatrix.val) = Q.rMatrix.val := by
    simp only [D, S, Q.map_antipode_rMatrix]
  have h := congrArg (antipodeAction (1 : A)) hd
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.val
  rw [Q.drinfeldElement_eq_sum hs]
  simpa [hs, D, S, antipode_mul_antidistrib] using h

/-- The inverse R-matrix supplies a two-sided inverse for the Drinfeld element. -/
theorem isUnit_drinfeldElement : IsUnit Q.drinfeldElement := by
  let S := antipode K (A := A)
  let u := Q.drinfeldElement
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.inv
  let v := ∑ i ∈ s, S i.2 * S (S i.1)
  have h := antipodeAction_mul (1 : A) Q.rMatrix.val Q.rMatrix.inv
  rw [Q.rMatrix.val_inv, Q.antipodeAction_one_rMatrix, hs,
    Algebra.TensorProduct.one_def] at h
  have hv : v * u = 1 := by
    simpa [v, u, S, Finset.sum_mul, mul_assoc, ← Q.drinfeldElement_mul] using h.symm
  have hv' := congrArg (fun x => S (S x)) hv
  have huv : u * v = 1 := by
    rw [Q.drinfeldElement_mul]
    simpa [u, S, antipode_mul_antidistrib, Q.antipode_antipode_drinfeldElement] using hv'
  exact ⟨⟨u, v, huv, hv⟩, rfl⟩

/-- The square of the antipode is conjugation by the Drinfeld unit. -/
theorem antipode_antipode_eq_conjugate (u : Aˣ) (hu : u.val = Q.drinfeldElement) (a : A) :
    antipode K (antipode K a) = u.val * a * u.inv := by
  rw [hu, Q.drinfeldElement_mul, ← hu, mul_assoc, u.val_inv, mul_one]

/-- Bijectivity of conjugation makes the antipode itself bijective. -/
theorem bijective_antipode (Q : QuasitriangularHopfAlgebra K A) :
    Function.Bijective (antipode K : A →ₗ[K] A) := by
  obtain ⟨u, hu⟩ := Q.isUnit_drinfeldElement
  let S := antipode K (A := A)
  have he : (S ∘ S) = u⁻¹.mulRight ∘ u.mulLeft := funext (Q.antipode_antipode_eq_conjugate u hu)
  have hb : Function.Bijective (S ∘ S) := he ▸ u⁻¹.mulRight.bijective.comp u.mulLeft.bijective
  exact ⟨hb.injective.of_comp, hb.surjective.of_comp⟩

end Turaev94.QuasitriangularHopfAlgebra
