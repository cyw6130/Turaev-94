/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.RepProofs.Ribbon

/-!
# The ribbon trace and the projective quantum trace
-/

@[expose] public section

namespace Turaev94.FiniteProjectiveRep

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

noncomputable section

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

variable (H : RibbonHopfAlgebra K A) (X : FiniteProjectiveRep K A)

private theorem projectiveTrace_eq_sum {s : Finset (X × Dual K A X)}
    (hs : coevaluationTensor X = ∑ i ∈ s, tmul K A i.1 i.2) (f : X →ₗ[K] X) :
    LinearMap.projectiveTrace K X f = ∑ i ∈ s, dualEquiv K A X i.2 (f i.1) := by
  have hf : f = ∑ i ∈ s, (dualEquiv K A X i.2).smulRight (f i.1) := by
    ext x
    simpa using congrArg f (sum_dual_apply_smul X hs x).symm
  calc
    _ = LinearMap.projectiveTrace K X (∑ i ∈ s, (dualEquiv K A X i.2).smulRight (f i.1)) :=
      congrArg (LinearMap.projectiveTrace K X) hf
    _ = _ := by simp only [map_sum, LinearMap.projectiveTrace_smulRight]

private theorem trace_cup (f : X →ₗ[A] X) (r : Trivial K A) :
    trivialEquiv K A (dualEval K A X (crossing H.toQuasitriangularHopfAlgebra X (dual K A X)
      (tensorMap K A (twistEquiv H X).toLinearMap (LinearMap.id (M := Dual K A X))
        (tensorMap K A f (LinearMap.id (M := Dual K A X)) (coevaluationMap X r))))) =
      H.quantumTrace f * trivialEquiv K A r := by
  obtain ⟨s, hs⟩ := exists_coevaluation_sum X
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset H.rMatrix.val
  rw [coevaluationMap_eq_sum X hs]
  simp only [map_sum, tensorMap_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
  have hcross (x : X) (φ : Dual K A X) :
      trivialEquiv K A (dualEval K A X (crossing H.toQuasitriangularHopfAlgebra X (dual K A X)
        (tmul K A x φ))) = dualEquiv K A X φ (H.drinfeldElement • x) := by
    erw [crossing_tmul_sum H.toQuasitriangularHopfAlgebra X (dual K A X) ht]
    change trivialEquiv K A (dualEval K A X (∑ j ∈ t, tmul K A (j.2 • φ) (j.1 • x))) = _
    simp only [map_sum, dualEval_tmul, LinearEquiv.apply_symm_apply, dualEquiv_smul_apply,
      H.toQuasitriangularHopfAlgebra.drinfeldElement_eq_sum ht, Finset.sum_smul, mul_smul]
  erw [map_sum, map_sum, map_sum]
  rw [RibbonHopfAlgebra.quantumTrace, RibbonHopfAlgebra.weightedTrace, projectiveTrace_eq_sum X hs,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  erw [hcross]
  change dualEquiv K A X i.2 (H.drinfeldElement • H.universalTwist.val •
    f (trivialEquiv K A r • i.1)) = dualEquiv K A X i.2 (H.pivotalElement • f i.1) * _
  rw [f.map_smul_of_tower (trivialEquiv K A r), smul_comm H.universalTwist.val (trivialEquiv K A r),
    smul_comm H.drinfeldElement (trivialEquiv K A r), map_smul, smul_eq_mul, mul_comm,
    RibbonHopfAlgebra.pivotalElement, mul_smul]

/-- Turaev XI.3.3 for the cup and cap of the contragredient over the ground ring. -/
theorem ribbonTrace_eq_quantumTrace (f : X ⟶ X) :
    letI := braidedCategory H.toQuasitriangularHopfAlgebra
    letI := rigidCategory (K := K) (A := A)
    letI := balancedCategory H
    letI := ribbonCategory H
    ribbonTrace f = H.quantumTrace f.hom.hom • 𝟙 (𝟙_ (FiniteProjectiveRep K A)) := by
  let _ := braidedCategory H.toQuasitriangularHopfAlgebra
  let _ := rigidCategory (K := K) (A := A)
  let _ := balancedCategory H
  let _ := ribbonCategory H
  rw [ribbonTrace_eq]
  apply hom_ext
  intro r
  change Trivial K A at r
  apply (trivialEquiv K A).injective
  refine (trace_cup H X f.hom.hom r).trans ?_
  change _ = trivialEquiv K A (algebraMap K A (H.quantumTrace f.hom.hom) • r)
  rw [IsScalarTower.algebraMap_smul, map_smul, smul_eq_mul]

end

end Turaev94.FiniteProjectiveRep
