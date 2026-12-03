/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.ModularCategories.Multiplicity

import Turaev94.Providers.ModularSemisimpleVerlinde

/-!
# The Verlinde–Moore–Seiberg formula of Turaev II.4.5.1
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

theorem SemisimpleCategory.verlinde_moore_seiberg (F : SemisimpleCategory K C I) :
    ∃ d : I → Kˣ, (∀ r, (d r).val = F.colorDim r) ∧
      ∀ i j r, (F.dimensionVector (F.obj i ⊗ F.obj j)).sum (fun k a ↦ a * F.hopfLinkMatrix k r) =
        (d r).inv * F.hopfLinkMatrix i r * F.hopfLinkMatrix j r :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.ModularSemisimpleVerlinde.result F
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
