/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.ModularCategories.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

import Turaev94.Providers.ModularGroup

/-!
# The projective modular-group action of Turaev II.3.8–3.9
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti
open scoped MatrixGroups

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

theorem ModularCategory.exists_projective_representation [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (rank : F.RankChoice) :
    ∃ (D Δ : Kˣ) (s t : Matrix.GeneralLinearGroup I K),
      D.val = rank.D ∧ Δ.val = F.anomaly ∧
      F.hopfLinkMatrix ^ 2 = (D.val ^ 2) • F.dualityMatrix ∧
      (Δ.val * D.inv ^ 2) • (F.hopfLinkMatrix * F.twistMatrix 1 * F.hopfLinkMatrix) =
        F.twistMatrix (-1) * F.hopfLinkMatrix * F.dualityMatrix * F.twistMatrix (-1) ∧
      s.val = D.inv • F.hopfLinkMatrix ∧ t.val = F.twistMatrix (-1) ∧
      s ^ 4 = 1 ∧ (t.val * s.val) ^ 3 = (Δ.val * D.inv) • s.val ^ 2 ∧
      ∃! ρ : SL(2, ℤ) →* Matrix.ProjGenLinGroup I K,
        ρ ModularGroup.S = Matrix.ProjGenLinGroup.mk s ∧
        ρ ModularGroup.T = Matrix.ProjGenLinGroup.mk t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.ModularGroup.result F rank
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
