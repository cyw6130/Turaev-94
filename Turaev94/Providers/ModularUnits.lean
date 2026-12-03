/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Basic
import Turaev94.ModularCategories.ModularProofs.Balancing

/-!
# Invertibility of the anomaly and ranks in Turaev II.1.6 and II.3.2
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

namespace Providers.ModularUnits

/-- Invertibility of the negative Gauss sum, the global dimension, and every rank. -/
theorem result [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) :
    IsUnit F.anomaly ∧ IsUnit F.globalDimension ∧ ∀ rank : F.RankChoice, IsUnit rank.D :=
  ⟨F.isUnit_anomaly, F.isUnit_globalDimension, F.isUnit_rank⟩

end Providers.ModularUnits

end Turaev94
