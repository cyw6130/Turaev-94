/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.RibbonHopf.Basic

import Turaev94.Providers.HopfDrinfeld

/-!
# The Drinfeld unit and the antipode
-/

@[expose] public section

namespace Turaev94

open scoped TensorProduct

theorem QuasitriangularHopfAlgebra.exists_drinfeldUnit {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (Q : QuasitriangularHopfAlgebra K A) :
    ∃ u : Aˣ, u.val = Q.drinfeldElement ∧
      Coalgebra.comul u.val * (TensorLeg.flip K A Q.rMatrix.val * Q.rMatrix.val) =
        u.val ⊗ₜ[K] u.val ∧
      (∀ a : A, HopfAlgebra.antipode K (HopfAlgebra.antipode K a) = u.val * a * u.inv) ∧
      Function.Bijective (HopfAlgebra.antipode K : A →ₗ[K] A) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.HopfDrinfeld.result Q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
