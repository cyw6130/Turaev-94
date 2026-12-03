/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Basic
import Turaev94.RibbonHopf.DrinfeldProofs.Coproduct
import Turaev94.RibbonHopf.DrinfeldProofs.Unit

/-!
# Provider for `Turaev94.QuasitriangularHopfAlgebra.exists_drinfeldUnit`
-/

@[expose] public section

namespace Turaev94.Providers.HopfDrinfeld

open scoped TensorProduct

/-- The Drinfeld unit, its coproduct and its action on the algebra by conjugation. -/
public theorem result {K A : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] (Q : QuasitriangularHopfAlgebra K A) :
    ∃ u : Aˣ, u.val = Q.drinfeldElement ∧
      Coalgebra.comul u.val * (TensorLeg.flip K A Q.rMatrix.val * Q.rMatrix.val) =
        u.val ⊗ₜ[K] u.val ∧
      (∀ a : A, HopfAlgebra.antipode K (HopfAlgebra.antipode K a) = u.val * a * u.inv) ∧
      Function.Bijective (HopfAlgebra.antipode K : A →ₗ[K] A) := by
  obtain ⟨u, hu⟩ := Q.isUnit_drinfeldElement
  exact ⟨u, hu, hu ▸ Q.comul_drinfeldElement_mul_monodromy,
    Q.antipode_antipode_eq_conjugate u hu, Q.bijective_antipode⟩

end Turaev94.Providers.HopfDrinfeld
