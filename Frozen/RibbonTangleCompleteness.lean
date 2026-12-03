/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Projection
public import Turaev94.RibbonGraphs.Juxtaposition

import Turaev94.Providers.RibbonTangleCompleteness

/-!
# Generation and completeness for colored ribbon tangles (Turaev I.3.1.1 and I.3.3)
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory StandardProjection

theorem ribbonTangle_word_presentation {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (s t : List (SignedColor C)) :
    let realizes {a b : List (SignedColor C)} (w : RibbonWord a b) (g : RibbonTangleHom C a b) :=
      ∃ (K : ColoredRibbonTangle C a b) (D : StandardProjection K.val) (d : SlicedProjection D),
        d.realization = g.toRibbonGraphHom ∧ WordEquiv false d.readWord w
    (∀ G : ColoredRibbonTangle C s t, ∃ (H : ColoredRibbonTangle C s t)
      (D : StandardProjection H.val) (d : SlicedProjection D),
        d.realization = G.val.isotopyClass ∧ d.readWord.CouponFree) ∧
    (∀ w : RibbonWord s t, w.CouponFree → ∃! g : RibbonTangleHom C s t, realizes w g) ∧
    (∀ (u : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord t u)
      (G : ColoredRibbonTangle C s t) (H : ColoredRibbonTangle C t u) (g : RibbonTangleHom C s u),
      realizes f (Quotient.mk _ G) → realizes h (Quotient.mk _ H) →
        (realizes (f.comp h) g ↔
          ∃ K : ColoredRibbonTangle C s u, Nonempty (StackedRepresentative G.val H.val K.val) ∧ Quotient.mk _ K = g)) ∧
    (∀ (u v : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord u v)
      (G : ColoredRibbonTangle C s t) (H : ColoredRibbonTangle C u v) (g : RibbonTangleHom C (s ++ u) (t ++ v)),
      realizes f (Quotient.mk _ G) → realizes h (Quotient.mk _ H) →
        (realizes (f.tensor h) g ↔
          ∃ K : ColoredRibbonTangle C (s ++ u) (t ++ v), IsJuxtaposition G.val H.val K.val ∧ Quotient.mk _ K = g)) ∧
    ∀ {G H : ColoredRibbonTangle C s t} {D : StandardProjection G.val} {E : StandardProjection H.val}
      (d : SlicedProjection D) (e : SlicedProjection E),
      d.realization = e.realization ↔ WordEquiv false d.readWord e.readWord :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94.RibbonGraphs
-- FROZEN_ANCHOR_SUFFIX_END
