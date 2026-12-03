/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.KirbyCalculus.SurgeryEvaluation

import Turaev94.Providers.SurgeryNormalization

/-!
# Well-definedness of the normalized evaluation on sliced surgery diagrams
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory KirbyCalculus TauCeti

theorem ModularCategory.exists_unique_surgery_evaluation {K C I : Type*} [CommRing K]
    [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
    [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (rank : F.RankChoice) :
    ∃! tau : (m : ℕ) → SlicedSurgeryDiagram C m → K, ∃ D Δ : Kˣ,
      D.val = rank.D ∧ Δ.val = F.anomaly ∧
      ∀ m (d : SlicedSurgeryDiagram C m), tau m d =
        ((Δ ^ d.signature * D ^ (-d.signature - (m : ℤ) - 1) : Kˣ) : K) *
          d.kirbySum F.toTuraevFamily.toTuraevColors :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.SurgeryNormalization.result F rank
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
