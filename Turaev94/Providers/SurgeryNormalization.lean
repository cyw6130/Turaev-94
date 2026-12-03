/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.SurgeryEvaluation
import Turaev94.ModularCategories.ModularProofs.Balancing

/-!
# Well-definedness of the normalized evaluation on sliced surgery diagrams
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory KirbyCalculus TauCeti

namespace Providers.SurgeryNormalization

/-- The rank and anomaly units determine a unique normalized surgery evaluation. -/
theorem result {K C I : Type*} [CommRing K]
    [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
    [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (rank : F.RankChoice) :
    ∃! tau : (m : ℕ) → SlicedSurgeryDiagram C m → K, ∃ D Δ : Kˣ,
      D.val = rank.D ∧ Δ.val = F.anomaly ∧
      ∀ m (d : SlicedSurgeryDiagram C m), tau m d =
        ((Δ ^ d.signature * D ^ (-d.signature - (m : ℤ) - 1) : Kˣ) : K) *
          d.kirbySum F.toTuraevFamily.toTuraevColors := by
  obtain ⟨D, hD⟩ := F.isUnit_rank rank
  obtain ⟨Δ, hΔ⟩ := F.isUnit_anomaly
  refine ⟨fun m d ↦ _ * d.kirbySum F.toTuraevFamily.toTuraevColors,
    ⟨D, Δ, hD, hΔ, fun _ _ ↦ rfl⟩, ?_⟩
  rintro tau ⟨D', Δ', hD', hΔ', h⟩
  obtain rfl : D' = D := Units.ext (hD'.trans hD.symm)
  obtain rfl : Δ' = Δ := Units.ext (hΔ'.trans hΔ.symm)
  exact funext fun m ↦ funext (h m)

end Providers.SurgeryNormalization

end Turaev94
