/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Basic

/-!
# Intertwining, monodromy and the Yang–Baxter equation
-/

@[expose] public section

namespace Turaev94.QuasitriangularHopfAlgebra

open scoped TensorProduct
open TensorLeg

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

/-- Comultiplication commutes with the monodromy tensor. -/
theorem comul_commute_monodromy (Q : QuasitriangularHopfAlgebra K A) (a : A) :
    Commute (Coalgebra.comul a) (TensorLeg.flip K A Q.rMatrix.val * Q.rMatrix.val) := by
  let τ := Algebra.TensorProduct.comm K A A
  have hflip := congrArg τ (Q.intertwine a)
  change τ (Q.rMatrix.val * Coalgebra.comul a) = τ (τ (Coalgebra.comul a) * Q.rMatrix.val) at hflip
  have hτ (t : A ⊗[K] A) : τ (τ t) = t := (TensorProduct.comm K A A).symm_apply_apply t
  rw [map_mul, map_mul, hτ] at hflip
  have hinter : τ (Coalgebra.comul a) * Q.rMatrix.val = Q.rMatrix.val * Coalgebra.comul a :=
    (Q.intertwine a).symm
  change Coalgebra.comul a * (τ Q.rMatrix.val * Q.rMatrix.val) = _
  rw [← mul_assoc, ← hflip, mul_assoc, hinter, ← mul_assoc]
  rfl

/-- Intertwining the second tensor factor with the opposite coproduct gives QYBE. -/
theorem rMatrix_yang_baxter (Q : QuasitriangularHopfAlgebra K A) :
    let r := Q.rMatrix.val
    leg12 K A r * leg13 K A r * leg23 K A r =
      leg23 K A r * leg13 K A r * leg12 K A r := by
  let swap := Algebra.TensorProduct.map (AlgHom.id K A)
    (Algebra.TensorProduct.comm K A A).toAlgHom
  let Δ := (Coalgebra.comul (R := K) (A := A)).lTensor A
  have h (t : A ⊗[K] A) :
      swap (Δ t) * leg23 K A Q.rMatrix.val = leg23 K A Q.rMatrix.val * Δ t := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      change (a ⊗ₜ[K] flip K A (Coalgebra.comul b)) * (1 ⊗ₜ[K] Q.rMatrix.val) =
        (1 ⊗ₜ[K] Q.rMatrix.val) * (a ⊗ₜ[K] Coalgebra.comul b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, Q.intertwine]
    | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  have h₁₃ (t : A ⊗[K] A) : swap (leg13 K A t) = leg12 K A t := by
    induction t using TensorProduct.inductionOn with
    | tmul => rfl
    | add x y hx hy => simpa only [leg13, leg12, map_add] using congrArg₂ (· + ·) hx hy
  have h₁₂ (t : A ⊗[K] A) : swap (leg12 K A t) = leg13 K A t := by
    induction t using TensorProduct.inductionOn with
    | tmul => rfl
    | add x y hx hy => simpa only [leg13, leg12, map_add] using congrArg₂ (· + ·) hx hy
  simpa only [Δ, Q.comul_right, map_mul, h₁₃, h₁₂, mul_assoc] using h Q.rMatrix.val

end Turaev94.QuasitriangularHopfAlgebra
