/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.LinearAlgebra.Trace.Projective

/-!
# Universal braiding, twist and quantum trace
The positive crossing is the flip after the action of the universal R-matrix.
All three-leg identities below use the bracketing A ⊗ (A ⊗ A).
-/

@[expose] public section

namespace Turaev94

open scoped TensorProduct

variable (K A : Type*) [CommRing K] [Ring A] [HopfAlgebra K A]

namespace TensorLeg

/-- Insert the unit in the last leg. -/
def leg12 (r : A ⊗[K] A) : A ⊗[K] (A ⊗[K] A) :=
  TensorProduct.map LinearMap.id ((TensorProduct.mk K A A).flip 1) r

/-- Insert the unit in the middle leg. -/
def leg13 (r : A ⊗[K] A) : A ⊗[K] (A ⊗[K] A) :=
  TensorProduct.map LinearMap.id (TensorProduct.mk K A A 1) r

/-- Insert the unit in the first leg. -/
def leg23 (r : A ⊗[K] A) : A ⊗[K] (A ⊗[K] A) := 1 ⊗ₜ[K] r

/-- Interchange the two tensor legs. -/
def flip (r : A ⊗[K] A) : A ⊗[K] A := TensorProduct.comm K A A r

end TensorLeg

open TensorLeg

/-- A universal R-matrix satisfying the three identities of Turaev XI.2.1. -/
structure QuasitriangularHopfAlgebra where
  rMatrix : (A ⊗[K] A)ˣ
  intertwine (a : A) :
    rMatrix.val * Coalgebra.comul a = TensorLeg.flip K A (Coalgebra.comul a) * rMatrix.val
  comul_left :
    TensorProduct.assoc K A A A ((Coalgebra.comul (R := K)).rTensor A rMatrix.val) =
      leg13 K A rMatrix.val * leg23 K A rMatrix.val
  comul_right :
    (Coalgebra.comul (R := K)).lTensor A rMatrix.val =
      leg13 K A rMatrix.val * leg12 K A rMatrix.val

variable {K A}

/-- The Drinfeld element obtained by flipping, applying the antipode, then multiplying. -/
def QuasitriangularHopfAlgebra.drinfeldElement (Q : QuasitriangularHopfAlgebra K A) : A :=
  LinearMap.mul' K A ((HopfAlgebra.antipode K).rTensor A (TensorLeg.flip K A Q.rMatrix.val))

variable (K A)

/-- Turaev XI.3.1, equation (3.1.a). The twist acts directly on representations. -/
structure RibbonHopfAlgebra extends QuasitriangularHopfAlgebra K A where
  universalTwist : Aˣ
  central (a : A) : Commute universalTwist.val a
  comul_twist : Coalgebra.comul universalTwist.val =
    TensorLeg.flip K A rMatrix.val * rMatrix.val * (universalTwist.val ⊗ₜ[K] universalTwist.val)
  antipode_twist : HopfAlgebra.antipode K universalTwist.val = universalTwist.val

private abbrev counitPair : A ⊗[K] A →ₐ[K] K :=
  Algebra.TensorProduct.productMap (Bialgebra.counitAlgHom K A) (Bialgebra.counitAlgHom K A)

private theorem counitPair_comul (a : A) :
    counitPair K A (Coalgebra.comul a) = Bialgebra.counitAlgHom K A a := by
  let f := Algebra.TensorProduct.productMap (AlgHom.id K K) (Bialgebra.counitAlgHom K A)
  have h : (counitPair K A).toLinearMap =
      f.toLinearMap ∘ₗ (Coalgebra.counit (R := K)).rTensor A := by
    ext x y
    rfl
  change (counitPair K A).toLinearMap _ = _
  rw [h, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  change 1 * Bialgebra.counitAlgHom K A a = _
  exact one_mul _

private theorem counitPair_rMatrix (Q : QuasitriangularHopfAlgebra K A) :
    counitPair K A Q.rMatrix.val = 1 := by
  let e := counitPair K A
  let e₃ := Algebra.TensorProduct.productMap (Bialgebra.counitAlgHom K A) e
  have hΔ : e₃.toLinearMap ∘ₗ (Coalgebra.comul (R := K)).lTensor A = e.toLinearMap := by
    ext x y
    change Bialgebra.counitAlgHom K A x * e (Coalgebra.comul y) = _
    rw [counitPair_comul]
    rfl
  have h₁₃ (r : A ⊗[K] A) : e₃ (leg13 K A r) = e r := by
    induction r using TensorProduct.inductionOn with
    | tmul a b =>
      change _ * (Bialgebra.counitAlgHom K A 1 * _) = _
      rw [map_one (Bialgebra.counitAlgHom K A), one_mul]
      rfl
    | add x y hx hy => simpa only [leg13, map_add] using congrArg₂ (· + ·) hx hy
  have h₁₂ (r : A ⊗[K] A) : e₃ (leg12 K A r) = e r := by
    induction r using TensorProduct.inductionOn with
    | tmul a b =>
      change _ * (_ * Bialgebra.counitAlgHom K A 1) = _
      rw [map_one (Bialgebra.counitAlgHom K A), mul_one]
      rfl
    | add x y hx hy => simpa only [leg12, map_add] using congrArg₂ (· + ·) hx hy
  have h := congrArg e₃ Q.comul_right
  rw [map_mul, h₁₃, h₁₂] at h
  have he := LinearMap.congr_fun hΔ Q.rMatrix.val
  change e₃ ((Coalgebra.comul (R := K)).lTensor A Q.rMatrix.val) = e Q.rMatrix.val at he
  rw [he] at h
  apply (Q.rMatrix.isUnit.map e).mul_right_inj.mp
  simpa only [mul_one] using h.symm

/-- The twist acts trivially on the tensor unit (Turaev XI.3.1). -/
@[simp]
theorem RibbonHopfAlgebra.counit_universalTwist (H : RibbonHopfAlgebra K A) :
    Coalgebra.counit (R := K) H.universalTwist.val = 1 := by
  let e := counitPair K A
  have hflip (r : A ⊗[K] A) : e (TensorLeg.flip K A r) = e r := by
    induction r using TensorProduct.inductionOn with
    | tmul a b => exact mul_comm _ _
    | add x y hx hy => simpa only [TensorLeg.flip, map_add] using congrArg₂ (· + ·) hx hy
  have h := congrArg e H.comul_twist
  change counitPair K A _ = e _ at h
  rw [counitPair_comul, map_mul, map_mul, hflip,
    counitPair_rMatrix K A H.toQuasitriangularHopfAlgebra, one_mul, one_mul] at h
  change Bialgebra.counitAlgHom K A H.universalTwist.val = 1
  apply (H.universalTwist.isUnit.map (Bialgebra.counitAlgHom K A)).mul_right_inj.mp
  change Bialgebra.counitAlgHom K A _ = Bialgebra.counitAlgHom K A _ *
    Bialgebra.counitAlgHom K A _ at h
  simpa only [mul_one] using h.symm

namespace RibbonHopfAlgebra

variable {K A} (H : RibbonHopfAlgebra K A)

/-- The pivotal element implementing the double antipode. -/
def pivotalElement : A := H.drinfeldElement * H.universalTwist.val

variable {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M] [Module.Projective K M]

/-- The linear functional obtained by inserting the pivotal element before a ground endomorphism. -/
noncomputable def weightedTrace (ρ : A →ₐ[K] Module.End K M) (f : M →ₗ[K] M) : K :=
  LinearMap.projectiveTrace K M (ρ H.pivotalElement ∘ₗ f)

variable [Module A M] [IsScalarTower K A M]

/-- Turaev XI.3.3, quantum trace on endomorphisms of a finite projective representation. -/
noncomputable def quantumTrace (f : M →ₗ[A] M) : K :=
  H.weightedTrace (Algebra.lsmul K K M) (f.restrictScalars K)

/-- Evaluation by the ordinary matrix trace whenever the underlying module is free. -/
theorem quantumTrace_eq_trace [Module.Free K M] (f : M →ₗ[A] M) :
    H.quantumTrace f =
      LinearMap.trace K M (Algebra.lsmul K K M H.pivotalElement ∘ₗ f.restrictScalars K) := by
  rw [quantumTrace, weightedTrace, LinearMap.projectiveTrace_eq_trace]

end RibbonHopfAlgebra

end Turaev94
