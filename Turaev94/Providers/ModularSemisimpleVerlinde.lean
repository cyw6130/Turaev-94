/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Multiplicity
import Turaev94.ModularCategories.MultiplicityProofs.HopfMultiplicity
import Turaev94.ModularCategories.MultiplicityProofs.TracePairing

/-!
# Provider for Turaev II.4.5.1
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

namespace Providers.ModularSemisimpleVerlinde

/-- The Verlinde–Moore–Seiberg identity for semisimple ribbon categories. -/
public theorem result (F : SemisimpleCategory K C I) :
    ∃ d : I → Kˣ, (∀ r, (d r).val = F.colorDim r) ∧
      ∀ i j r, (F.dimensionVector (F.obj i ⊗ F.obj j)).sum (fun k a ↦ a * F.hopfLinkMatrix k r) =
        (d r).inv * F.hopfLinkMatrix i r * F.hopfLinkMatrix j r := by
  choose d hd using F.isUnit_colorDim
  refine ⟨d, hd, fun i j r ↦ ?_⟩
  rw [F.sum_dimensionVector_hopfLinkMatrix, F.scalarTrace_monodromy_comm,
    F.scalarTrace_monodromy_tensor, F.hopfScalar_eq_mul_inv j r (d r) (hd r),
    F.scalarTrace_monodromy_comm]
  change _ * F.hopfLinkMatrix i r = _
  ac_rfl

end Providers.ModularSemisimpleVerlinde

end Turaev94
