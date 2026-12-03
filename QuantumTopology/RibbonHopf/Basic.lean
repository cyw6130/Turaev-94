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

namespace QuantumTopology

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

/-- A universal R-matrix satisfying the three identities of manuscript lines 466–481. -/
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

/-- Turaev's convention uses the universal twist acting directly on a representation. -/
structure RibbonHopfAlgebra extends QuasitriangularHopfAlgebra K A where
  universalTwist : Aˣ
  central (a : A) : Commute universalTwist.val a
  comul_twist : Coalgebra.comul universalTwist.val =
    TensorLeg.flip K A rMatrix.val * rMatrix.val * (universalTwist.val ⊗ₜ[K] universalTwist.val)
  antipode_twist : HopfAlgebra.antipode K universalTwist.val = universalTwist.val
  counit_twist : Coalgebra.counit (R := K) universalTwist.val = 1

namespace RibbonHopfAlgebra

variable {K A} (H : RibbonHopfAlgebra K A)

/-- The pivotal element implementing the double antipode. -/
def pivotalElement : A := H.drinfeldElement * H.universalTwist.val

variable {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M] [Module.Projective K M]

/-- Quantum trace of a linear operator in a finite projective representation. -/
noncomputable def quantumTrace (ρ : A →ₐ[K] Module.End K M) (f : M →ₗ[K] M) : K :=
  LinearMap.projectiveTrace K M (ρ H.pivotalElement ∘ₗ f)

/-- Evaluation by the ordinary matrix trace whenever the underlying module is free. -/
theorem quantumTrace_eq_trace [Module.Free K M] (ρ : A →ₐ[K] Module.End K M)
    (f : M →ₗ[K] M) :
    H.quantumTrace ρ f = LinearMap.trace K M (ρ H.pivotalElement ∘ₗ f) := by
  rw [quantumTrace, LinearMap.projectiveTrace_eq_trace]

end RibbonHopfAlgebra

end QuantumTopology
