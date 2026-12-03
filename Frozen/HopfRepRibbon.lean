/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.RibbonCategories.Basic
public import Turaev94.RibbonHopf.Basic
public import Turaev94.RibbonHopf.Representation

import Turaev94.Providers.HopfRepRibbon

/-!
# The ribbon category of finite projective representations
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

theorem RibbonHopfAlgebra.exists_ribbon_rep {K A : Type*} [CommRing K] [Ring A]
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
        H.quantumTrace f.hom.hom • 𝟙 (𝟙_ C) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.HopfRepRibbon.result H
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
