/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.RepProofs.Hexagon
public import Turaev94.RibbonHopf.RepProofs.Duality

/-!
# The universal twist and its compatibility with duality
-/

@[expose] public section

namespace Turaev94.FiniteProjectiveRep

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

noncomputable section

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

variable (H : RibbonHopfAlgebra K A)
/-- Multiplication by Turaev's central twist unit. -/
def twistEquiv (X : FiniteProjectiveRep K A) : X ≃ₗ[A] X where
  toFun x := H.universalTwist.val • x
  invFun x := H.universalTwist.inv • x
  left_inv x := by simp only [← mul_smul, H.universalTwist.inv_val, one_smul]
  right_inv x := by simp only [← mul_smul, H.universalTwist.val_inv, one_smul]
  map_add' := smul_add _
  map_smul' a x := by rw [RingHom.id_apply, ← mul_smul, ← mul_smul, (H.central a).eq]

/-- Monodromy acts on the underlying tensor product by `R₂₁ R`. -/
theorem tensorEquiv_crossing_crossing (X Y : FiniteProjectiveRep K A) (z : Tensor K A X Y) :
    tensorEquiv K A X Y (crossing H.toQuasitriangularHopfAlgebra Y X
      (crossing H.toQuasitriangularHopfAlgebra X Y z)) =
      tensorPairAction K A X Y (TensorLeg.flip K A H.rMatrix.val * H.rMatrix.val)
        (tensorEquiv K A X Y z) := by
  rw [tensorEquiv_crossing, tensorEquiv_crossing, comm_pair_action, map_mul, mul_apply_eq_comp]
  simp

/-- The balancing identity is the coproduct formula for the universal twist. -/
@[instance_reducible] def balancedCategory :
    letI := braidedCategory H.toQuasitriangularHopfAlgebra
    BalancedCategory (FiniteProjectiveRep K A) := by
  let _ := braidedCategory H.toQuasitriangularHopfAlgebra
  refine { twist := NatIso.ofComponents (fun X => repIso (twistEquiv H X)) ?_, twist_tensor := ?_ }
  · intro X Y f
    apply hom_ext
    intro x
    exact (map_smul f.hom.hom H.universalTwist.val x).symm
  · intro X Y
    apply tensor_hom_ext
    intro x y
    apply (tensorEquiv K A X Y).injective
    change tensorEquiv K A X Y (H.universalTwist.val • tmul K A x y) =
      tensorEquiv K A X Y (crossing H.toQuasitriangularHopfAlgebra Y X
        (crossing H.toQuasitriangularHopfAlgebra X Y
          (tensorMap K A (twistEquiv H X).toLinearMap (twistEquiv H Y).toLinearMap (tmul K A x y))))
    rw [tensorEquiv_crossing_crossing, tensorMap_tmul, tensorEquiv_smul, tensorAction_apply,
      H.comul_twist, map_mul, mul_apply_eq_comp, tensorEquiv_tmul, tensorEquiv_tmul,
      tensorPairAction_tmul]
    rfl

/-- The categorical mate evaluates by precomposition on the chosen contragredient. -/
theorem rightAdjointMate_apply [BraidedCategory (FiniteProjectiveRep K A)]
    {X Y : FiniteProjectiveRep K A} (f : X ⟶ Y) :
    letI := rigidCategory (K := K) (A := A)
    ∀ (φ : Dual K A Y) (x : X),
      dualEquiv K A X ((fᘁ).hom.hom φ) x = dualEquiv K A Y φ (f.hom.hom x) := by
  let _ := rigidCategory (K := K) (A := A)
  intro φ x
  have h := congrArg (fun g : Yᘁ ⊗ X ⟶ 𝟙_ (FiniteProjectiveRep K A) =>
    trivialEquiv K A (g.hom.hom (tmul K A φ x))) (rightAdjointMate_comp_evaluation f)
  let g : Dual K A Y →ₗ[A] Dual K A X := (fᘁ).hom.hom
  change trivialEquiv K A (dualEval K A X (tensorMap K A g LinearMap.id (tmul K A φ x))) =
    trivialEquiv K A (dualEval K A Y (tensorMap K A LinearMap.id f.hom.hom (tmul K A φ x))) at h
  change dualEquiv K A X (g φ) x = _
  simpa only [tensorMap_tmul, LinearMap.id_apply, dualEval_tmul, LinearEquiv.apply_symm_apply] using h

/-- The antipode fixes the twist, so its action on the contragredient is the dual twist. -/
theorem ribbonCategory :
    letI := braidedCategory H.toQuasitriangularHopfAlgebra
    letI := rigidCategory (K := K) (A := A)
    letI := balancedCategory H
    RibbonCategory (FiniteProjectiveRep K A) := by
  let _ := braidedCategory H.toQuasitriangularHopfAlgebra
  let _ := rigidCategory (K := K) (A := A)
  let _ := balancedCategory H
  constructor
  intro X
  apply hom_ext
  intro φ
  change Dual K A X at φ
  apply (dualEquiv K A X).injective
  ext x
  change dualEquiv K A X (H.universalTwist.val • (φ : Dual K A X)) x = _
  rw [dualEquiv_smul_apply, H.antipode_twist]
  exact (rightAdjointMate_apply (BalancedCategory.twist.hom.app X) φ x).symm

end

end Turaev94.FiniteProjectiveRep
