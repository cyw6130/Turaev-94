/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.RepProofs.Coevaluation
public import Turaev94.RibbonHopf.RepProofs.Tensor

/-!
# Exact pairing with the contragredient
-/

@[expose] public section

namespace Turaev94.FiniteProjectiveRep

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

noncomputable section

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

variable (X : FiniteProjectiveRep K A)

private theorem triangle_dual (φ : Dual K A X) (r : Trivial K A) :
    lid K A _ (tensorMap K A (dualEval K A X) LinearMap.id
      ((assoc K A _ _ _).symm (tensorMap K A LinearMap.id (coevaluationMap X)
        (tmul K A φ r)))) = rid K A _ (tmul K A φ r) := by
  obtain ⟨s, hs⟩ := exists_coevaluation_sum X
  rw [tensorMap_tmul, LinearMap.id_apply, rid_tmul]
  rw [coevaluationMap_eq_sum X hs, tmul_sum]
  simp only [map_sum, assoc_symm_tmul, tensorMap_tmul, lid_tmul, LinearMap.id_apply]
  apply (dualEquiv K A X).injective
  ext x
  change (dualEquiv K A X) (∑ i ∈ s, trivialEquiv K A
    (dualEval K A X (tmul K A φ (trivialEquiv K A r • i.1))) • i.2) x = _
  simp only [dualEval_tmul, LinearEquiv.apply_symm_apply, map_smul, map_sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  nth_rw 2 [← sum_dual_apply_smul X hs x]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private theorem triangle_vector (r : Trivial K A) (x : X) :
    rid K A _ (tensorMap K A LinearMap.id (dualEval K A X)
      (assoc K A _ _ _ (tensorMap K A (coevaluationMap X) LinearMap.id
        (tmul K A r x)))) = lid K A _ (tmul K A r x) := by
  obtain ⟨s, hs⟩ := exists_coevaluation_sum X
  rw [tensorMap_tmul, LinearMap.id_apply, lid_tmul]
  rw [coevaluationMap_eq_sum X hs, sum_tmul]
  simp only [map_sum, assoc_tmul, tensorMap_tmul, rid_tmul, LinearMap.id_apply]
  change (∑ i ∈ s, trivialEquiv K A (dualEval K A X (tmul K A i.2 x)) •
    (trivialEquiv K A r • i.1)) = _
  simp only [dualEval_tmul, LinearEquiv.apply_symm_apply, smul_comm _ (trivialEquiv K A r),
    ← Finset.smul_sum, sum_dual_apply_smul X hs]

/-- The Hopf evaluation and the finite projective cup satisfy both triangle identities. -/
@[instance_reducible] def contragredientPairing : ExactPairing X (dual K A X) where
  evaluation' := ofHom (dualEval K A X)
  coevaluation' := ofHom (coevaluationMap X)
  coevaluation_evaluation' := by
    apply (cancel_mono (λ_ (dual K A X)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply tensor_hom_ext
    intro φ r
    exact triangle_dual X φ r
  evaluation_coevaluation' := by
    apply (cancel_mono (ρ_ X).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply tensor_hom_ext
    intro r x
    exact triangle_vector X r x

/-- The chosen right dual has its ordinary contragredient action. -/
@[instance_reducible] def contragredientRightDual : HasRightDual X where
  rightDual := dual K A X
  exact := contragredientPairing X

/-- In the braided representation category the right pairings also supply left duals. -/
@[instance_reducible] def rigidCategory [BraidedCategory (FiniteProjectiveRep K A)] :
    RigidCategory (FiniteProjectiveRep K A) := by
  letI (Y : FiniteProjectiveRep K A) : HasRightDual Y := contragredientRightDual Y
  exact { rightDual := fun _ => inferInstance,
          leftDual := fun _ => BraidedCategory.hasLeftDualOfHasRightDual }

end

end Turaev94.FiniteProjectiveRep
