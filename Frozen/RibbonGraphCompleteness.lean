/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Juxtaposition

import Turaev94.Providers.RibbonGraphCompleteness

/-!
# Generation and completeness for colored ribbon graphs (Turaev I.3.1.1 and I.3.4)
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory StandardProjection

theorem ribbonGraph_word_presentation {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (s t : List (SignedColor C)) :
    (∀ G : ColoredRibbonSurface C s t, ∃ (H : ColoredRibbonSurface C s t)
      (D : StandardProjection H) (d : SlicedProjection D), d.realization = G.isotopyClass) ∧
    (∀ w : RibbonWord s t, ∃! g : RibbonGraphHom C s t,
      ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H) (d : SlicedProjection D),
        d.realization = g ∧ WordEquiv true d.readWord w) ∧
    (∀ (u : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord t u)
      (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C t u) (g : RibbonGraphHom C s u),
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
        ((f.comp h).Realizes g ↔
          ∃ K : ColoredRibbonSurface C s u, Nonempty (StackedRepresentative G H K) ∧ K.isotopyClass = g)) ∧
    (∀ (u v : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord u v)
      (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C u v) (g : RibbonGraphHom C (s ++ u) (t ++ v)),
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
        ((f.tensor h).Realizes g ↔
          ∃ K : ColoredRibbonSurface C (s ++ u) (t ++ v), IsJuxtaposition G H K ∧ K.isotopyClass = g)) ∧
    ∀ {G H : ColoredRibbonSurface C s t} {D : StandardProjection G} {E : StandardProjection H}
      (d : SlicedProjection D) (e : SlicedProjection E),
      d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94.RibbonGraphs
-- FROZEN_ANCHOR_SUFFIX_END
