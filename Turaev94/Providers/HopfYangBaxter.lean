/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Basic
import Turaev94.RibbonHopf.DrinfeldProofs.YangBaxter

/-!
# Provider for `Turaev94.QuasitriangularHopfAlgebra.yang_baxter`
-/

@[expose] public section

namespace Turaev94.Providers.HopfYangBaxter

/-- The universal quantum Yang–Baxter equation of Turaev XI.2.1. -/
public theorem result {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (Q : QuasitriangularHopfAlgebra K A) :
    let r := Q.rMatrix.val
    TensorLeg.leg12 K A r * TensorLeg.leg13 K A r * TensorLeg.leg23 K A r =
      TensorLeg.leg23 K A r * TensorLeg.leg13 K A r * TensorLeg.leg12 K A r :=
  Q.rMatrix_yang_baxter

end Turaev94.Providers.HopfYangBaxter
