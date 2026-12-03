/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.KirbyCalculus.ColoredPresentation

import Turaev94.Providers.KirbyInvariance

/-!
# Invariance of the normalized surgery evaluation on geometric pairs
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory KirbyCalculus TauCeti

theorem ModularCategory.exists_unique_kirby_invariant {K C I : Type*} [CommRing K]
    [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
    [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (rank : F.RankChoice) :
    ∃ D Δ : Kˣ, D.val = rank.D ∧ Δ.val = F.anomaly ∧
      (∀ (m : ℕ) (P : SurgeryPair C m) (c : Fin m → I),
        Nonempty (ColoredSurgeryProjection P (F.obj ∘ c))) ∧
      (∀ (m : ℕ) (P Q : SurgeryPair C m), SameUnorientedPresentation P Q →
        ∀ (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
          (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)),
          ColoredSurgeryProjection.kirbySum F.toTuraevFamily.toTuraevColors p =
            ColoredSurgeryProjection.kirbySum F.toTuraevFamily.toTuraevColors q) ∧
      ∃! tau : (Σ m, SurgeryPair C m) → K,
        (∀ (m : ℕ) (P : SurgeryPair C m)
          (d : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c)),
          tau ⟨m, P⟩ =
            ((Δ ^ P.link.signature * D ^ (-P.link.signature - (m : ℤ) - 1) : Kˣ) : K) *
              ColoredSurgeryProjection.kirbySum F.toTuraevFamily.toTuraevColors d) ∧
        (∀ m (P Q : SurgeryPair C m), SameUnorientedPresentation P Q → tau ⟨m,P⟩ = tau ⟨m,Q⟩) ∧
        ∀ P Q, KirbyEquivalent P Q → tau P = tau Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
