/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.RibbonHopf.Basic

import Turaev94.Providers.HopfYangBaxter

/-!
# The universal quantum Yang–Baxter equation
-/

@[expose] public section

namespace Turaev94

theorem QuasitriangularHopfAlgebra.yang_baxter {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (Q : QuasitriangularHopfAlgebra K A) :
    let r := Q.rMatrix.val
    TensorLeg.leg12 K A r * TensorLeg.leg13 K A r * TensorLeg.leg23 K A r =
      TensorLeg.leg23 K A r * TensorLeg.leg13 K A r * TensorLeg.leg12 K A r :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.HopfYangBaxter.result Q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
