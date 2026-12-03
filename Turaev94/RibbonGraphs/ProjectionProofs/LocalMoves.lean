/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations

/-!
# Local changes of sliced words

In Turaev I.4.2 and I.4.6, events on disjoint blocks may exchange levels.
Interchange also inserts a derivation into any fixed left and right
horizontal context. The local calculations below work with either value
of the coupon flag, including for tangles in I.4.4.
-/

@[expose] public section

namespace Turaev94.WordEquiv

open CategoryTheory RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {c : Bool} {a b d i j : List (SignedColor C)}

/-- Place a local move between the ordinary strands on either side of a singular level. -/
theorem in_context {f g : RibbonWord a b} (h : WordEquiv c f g)
    (l r : List (SignedColor C)) :
    WordEquiv c (((RibbonWord.id l).tensor f).tensor (.id r))
      (((RibbonWord.id l).tensor g).tensor (.id r)) :=
  (WordEquiv.tensor ((WordEquiv.refl _).tensor h) (.refl _))

/-- Two consecutive moves surrounded by the same strands can be read as a single
composition surrounded by those strands (I.4.2.1). -/
theorem comp_in_context (f : RibbonWord a b) (g : RibbonWord b d)
    (l r : List (SignedColor C)) :
    WordEquiv c
      ((((RibbonWord.id l).tensor f).tensor (.id r)).comp
        (((RibbonWord.id l).tensor g).tensor (.id r)))
      (((RibbonWord.id l).tensor (f.comp g)).tensor (.id r)) := by
  apply (WordEquiv.interchange _ _ _ _).symm.trans
  apply WordEquiv.tensor _ (WordEquiv.idComp _)
  exact (WordEquiv.interchange _ _ _ _).symm.trans
    ((WordEquiv.idComp _).tensor (.refl _))

/-- The lower event acts on the left block, then the upper one acts on the right block. -/
theorem left_then_right (f : RibbonWord a b) (g : RibbonWord i j) :
    WordEquiv c ((f.tensor (.id i)).comp ((RibbonWord.id b).tensor g)) (f.tensor g) :=
  (WordEquiv.interchange _ _ _ _).symm.trans
    ((WordEquiv.compId f).tensor (WordEquiv.idComp g))

/-- The two orders of independent singular levels give equivalent words (I.4.2.2). -/
theorem exchange_levels (f : RibbonWord a b) (g : RibbonWord i j) :
    WordEquiv c ((f.tensor (.id i)).comp ((RibbonWord.id b).tensor g))
      (((RibbonWord.id a).tensor g).comp (f.tensor (.id j))) := by
  apply (left_then_right f g).trans
  exact ((WordEquiv.interchange _ _ _ _).symm.trans
    ((WordEquiv.idComp f).tensor (WordEquiv.compId g))).symm

/-- A level exchange with the ordinary strands of the entire diagram included. -/
theorem exchange_levels_in_context (f : RibbonWord a b) (g : RibbonWord i j)
    (l r : List (SignedColor C)) :
    let wrap {s t : List (SignedColor C)} (w : RibbonWord s t) :=
      ((RibbonWord.id l).tensor w).tensor (.id r)
    WordEquiv c ((wrap (f.tensor (.id i))).comp (wrap ((RibbonWord.id b).tensor g)))
      ((wrap ((RibbonWord.id a).tensor g)).comp (wrap (f.tensor (.id j)))) := by
  exact (comp_in_context _ _ l r).trans
    (((exchange_levels f g).in_context l r).trans (comp_in_context _ _ l r).symm)

/-- Cancellation for the two downward orientations of Reidemeister II in I.4.4. -/
theorem crossing_down_down_cancel (sign : CrossingSign) (V W : C) :
    WordEquiv c
      ((crossing sign (down V) (down W)).comp (crossing sign.reverse (down W) (down V)))
      (RibbonWord.id [down V, down W]) := by
  cases sign with
  | pos => exact .tangle (.crossPosNeg V W)
  | neg => exact .tangle (.crossNegPos V W)

/-- Cancellation when the downward strand starts on the left of the upward strand. -/
theorem crossing_down_up_cancel (sign : CrossingSign) (V W : C) :
    WordEquiv c
      ((crossing sign (down V) (up W)).comp (crossing sign.reverse (up W) (down V)))
      (RibbonWord.id [down V, up W]) := by
  cases sign with
  | pos => exact .tangle (.mixedLeft .neg V W)
  | neg => exact .tangle (.mixedLeft .pos V W)

/-- Cancellation when the upward strand starts on the left of the downward strand. -/
theorem crossing_up_down_cancel (sign : CrossingSign) (V W : C) :
    WordEquiv c
      ((crossing sign (up V) (down W)).comp (crossing sign.reverse (down W) (up V)))
      (RibbonWord.id [up V, down W]) := by
  cases sign with
  | pos => exact .tangle (.mixedRight .pos W V)
  | neg => exact .tangle (.mixedRight .neg W V)

end Turaev94.WordEquiv
