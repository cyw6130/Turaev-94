/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.ModularCategories.Multiplicity

import Turaev94.Providers.ModularVerlinde

/-!
# The modular multiplicity formula of Turaev II.4.5.2
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

theorem ModularCategory.verlinde [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) :
    ∃ (G : Kˣ) (d : I → Kˣ), G.val = F.globalDimension ∧ (∀ r, (d r).val = F.colorDim r) ∧
      ∀ i j k, let M := F.MultiplicityModule i j k
        ∃ (_ : Module.Finite K M) (_ : Module.Projective K M),
          moduleDim K M = G.inv * ∑ r,
            (d r).inv * F.hopfLinkMatrix i r * F.hopfLinkMatrix j r *
              F.hopfLinkMatrix (F.dual k) r :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.ModularVerlinde.result F
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
