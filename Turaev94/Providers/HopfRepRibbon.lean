/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonCategories.Basic
public import Turaev94.RibbonHopf.Basic
public import Turaev94.RibbonHopf.Representation
import Turaev94.RibbonHopf.RepProofs.Trace

/-!
# Provider for `Turaev94.RibbonHopfAlgebra.exists_ribbon_rep`
-/

@[expose] public section

namespace Turaev94.Providers.HopfRepRibbon

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

public theorem result {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (H : RibbonHopfAlgebra K A) :
    let C := FiniteProjectiveRep K A
    ∃ (_ : BraidedCategory C) (_ : RigidCategory C) (_ : BalancedCategory C)
      (_ : RibbonCategory C),
      (∀ (X Y : C) (x : X) (y : Y),
        tensorEquiv K A Y X ((β_ X Y).hom.hom.hom (tmul K A x y)) =
          TensorProduct.comm K X Y
            (tensorPairAction K A X Y H.rMatrix.val (x ⊗ₜ[K] y))) ∧
      (∀ (X : C) (x : X), (BalancedCategory.twist.hom.app X).hom.hom x = H.universalTwist.val • x) ∧
      (∀ X : C, ∃ d : (Xᘁ : C) ≃ₗ[A] Dual K A X,
        ∀ (φ : (Xᘁ : C)) (x : X), trivialEquiv K A ((ε_ X Xᘁ).hom.hom (tmul K A φ x)) =
          dualEquiv K A X (d φ) x) ∧
      ∀ (X : C) (f : X ⟶ X), ribbonTrace f =
        H.quantumTrace f.hom.hom • 𝟙 (𝟙_ C) := by
  let _ := FiniteProjectiveRep.braidedCategory H.toQuasitriangularHopfAlgebra
  let _ := FiniteProjectiveRep.rigidCategory (K := K) (A := A)
  let _ := FiniteProjectiveRep.balancedCategory H
  let _ := FiniteProjectiveRep.ribbonCategory H
  refine ⟨‹BraidedCategory _›, ‹RigidCategory _›, ‹BalancedCategory _›, ‹RibbonCategory _›,
    ?_, fun _ _ => rfl, ?_, FiniteProjectiveRep.ribbonTrace_eq_quantumTrace H⟩
  · intro X Y x y
    exact (FiniteProjectiveRep.tensorEquiv_crossing H.toQuasitriangularHopfAlgebra X Y
      (tmul K A x y)).trans (by rw [tensorEquiv_tmul])
  · intro X
    refine ⟨LinearEquiv.refl A _, fun φ x => ?_⟩
    exact (congrArg (trivialEquiv K A) (dualEval_tmul K A X φ x)).trans
      ((trivialEquiv K A).apply_symm_apply _)

end Turaev94.Providers.HopfRepRibbon
