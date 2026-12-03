/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.RibbonHopf.Purification

import Turaev94.Providers.HopfModular

/-!
# The quasidominated representations of a modular Hopf algebra
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

theorem ModularHopfAlgebra.exists_quasimodular_rep {K A I : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] [Fintype I] [DecidableEq I] {H : RibbonHopfAlgebra K A}
    (D : ModularHopfAlgebra H I) :
    ∃ (_ : D.quasidominatedObjects.IsMonoidal),
      let C := D.QuasidominatedRep
      ∃ (_ : BraidedCategory C) (_ : RigidCategory C) (_ : BalancedCategory C) (_ : RibbonCategory C),
      (∀ (X Y : C) (x : X.obj) (y : Y.obj),
        tensorEquiv K A Y.obj X.obj ((β_ X Y).hom.hom.hom.hom (tmul K A x y)) =
          TensorProduct.comm K X.obj Y.obj
            (tensorPairAction K A X.obj Y.obj H.rMatrix.val (x ⊗ₜ[K] y))) ∧
      (∀ (X : C) (x : X.obj), (BalancedCategory.twist.hom.app X).hom.hom.hom x =
        H.universalTwist.val • x) ∧
      (∀ X : C, ∃ e : (Xᘁ : C).obj ≃ₗ[A] Dual K A X.obj,
        ∀ (φ : (Xᘁ : C).obj) (x : X.obj),
          trivialEquiv K A ((ε_ X Xᘁ).hom.hom.hom (tmul K A φ x)) = dualEquiv K A X.obj (e φ) x) ∧
      ∃ Q : QuasimodularCategory K C I,
        (∀ i, Q.obj i = D.color i) ∧ Q.unitColor = D.unitColor :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.HopfModular.result D
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
