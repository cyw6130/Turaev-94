/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.UnorientedPresentation
public import Turaev94.KirbyCalculus.InvarianceProofs.CoreAlignment
import Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.ExtremumCuts

/-!
# Independence of the Kirby sum from the unoriented presentation

A generic drawing has a complete slicing with a distinct mark for each
component. The two evaluated readings then give the same scalar after
dualizing precisely the reversed colors.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

/-- Turaev II.2.2.1 for arbitrary colored projections of either unoriented presentation. -/
theorem kirbySum_eq_of_sameUnorientedPresentation {K C I : Type*} [CommRing K]
    [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
    [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
    [Fintype I] [DecidableEq I] (F : ModularCategory K C I)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G} {E : StandardProjection H}
      (d : D.SlicedProjection) (e : E.SlicedProjection), d.realization = e.realization → WordEquiv true d.readWord e.readWord) :
    ∀ (m : ℕ) (P Q : SurgeryPair C m), SameUnorientedPresentation P Q →
      ∀ (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
        (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)),
        kirbySum F.toTuraevFamily.toTuraevColors p = kirbySum F.toTuraevFamily.toTuraevColors q :=
  fun _ P Q h p q ↦ kirbySum_eq_of_markedSlicings F complete
    (fun _ hg ↦ nonempty_markedSlicedProjection hg) P Q h p q

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
