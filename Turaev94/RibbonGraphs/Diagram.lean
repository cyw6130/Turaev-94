/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonCategories.Basic

/-!
# Sliced words in the ribbon tangle generators

A boundary is an ordered list of directed colors. Downward strands have sign
+1 and upward strands have sign −1 (Turaev 1994, I.2.2–2.3).
The generating words use I.(3.1.a). Cups and crossings in the other directions
expand using I.(2.5.d–e) and I.(3.1.b–c). The interpretation in a non-strict
ribbon category uses its associator and unitors at each juxtaposition.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti

universe v u

/-- An object and the direction of its core at a horizontal cut. -/
inductive SignedColor (C : Type u)
  | down (color : C)
  | up (color : C)
  deriving DecidableEq

/-- The two signs of a crossing or an integral single twist. -/
inductive CrossingSign
  | pos
  | neg
  deriving DecidableEq

namespace SignedColor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object attached to the strand at a cut (I.2.2). -/
def object : SignedColor C → C
  | down V => V
  | up V => Vᘁ

end SignedColor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Ordered tensor with the empty boundary interpreted as the tensor unit. -/
def boundaryObject : List (SignedColor C) → C
  | [] => 𝟙_ C
  | a :: s => a.object ⊗ boundaryObject s

/-- Split the ordered tensor at a horizontal juxtaposition of boundaries. -/
def boundaryAppendIso (s t : List (SignedColor C)) :
    boundaryObject (s ++ t) ≅ boundaryObject s ⊗ boundaryObject t :=
  match s with
  | [] => (λ_ (boundaryObject t)).symm
  | a :: r => whiskerLeftIso a.object (boundaryAppendIso r t) ≪≫
      (α_ a.object (boundaryObject r) (boundaryObject t)).symm

/-- The minimal family of elementary events in I.(3.1.a), with elementary coupons. -/
inductive RibbonGenerator : List (SignedColor C) → List (SignedColor C) → Type (max u v)
  | x (s : CrossingSign) (V W : C) : RibbonGenerator [.down V, .down W] [.down W, .down V]
  | z (s : CrossingSign) (V W : C) : RibbonGenerator [.down V, .up W] [.up W, .down V]
  | twist (s : CrossingSign) (V : C) : RibbonGenerator [.down V] [.down V]
  | cup (V : C) : RibbonGenerator [] [.down V, .up V]
  | cap (V : C) : RibbonGenerator [.up V, .down V] []
  | coupon {s t} (color : boundaryObject s ⟶ boundaryObject t) : RibbonGenerator s t

/-- Monoidal words on the generators, typed by their two ordered boundaries. -/
inductive RibbonWord : List (SignedColor C) → List (SignedColor C) → Type (max u v)
  | id (s) : RibbonWord s s
  | ofGenerator {s t} (f : RibbonGenerator s t) : RibbonWord s t
  | comp {s t u} (f : RibbonWord s t) (g : RibbonWord t u) : RibbonWord s u
  | tensor {s t s' t'} (f : RibbonWord s t) (g : RibbonWord s' t') :
      RibbonWord (s ++ s') (t ++ t')

namespace RibbonWord

open SignedColor

/-- The mixed crossing Y, expanded as in I.(3.1.b). -/
def y (sign : CrossingSign) (V W : C) : RibbonWord [up V, down W] [down W, up V] :=
  ((id [up V, down W]).tensor (.ofGenerator (.cup V))).comp <|
    (((id [up V]).tensor (.ofGenerator (.x sign W V))).tensor (id [up V])).comp <|
    (ofGenerator (.cap V)).tensor (id [down W, up V])

/-- The upward-upward crossing T, expanded as in I.(3.1.c). -/
def t (sign : CrossingSign) (V W : C) : RibbonWord [up V, up W] [up W, up V] :=
  ((id [up V, up W]).tensor (.ofGenerator (.cup V))).comp <|
    (((id [up V]).tensor (y sign W V)).tensor (id [up V])).comp <|
    (ofGenerator (.cap V)).tensor (id [up W, up V])

/-- The opposite cup of I.(2.5.d). -/
def cupNeg (V : C) : RibbonWord [] [up V, down V] :=
  (.ofGenerator (.cup V) : RibbonWord _ _).comp <|
    (.ofGenerator (.z .pos V V) : RibbonWord _ _).comp <|
    (id [up V]).tensor (.ofGenerator (.twist .neg V))

/-- The opposite cap of I.(2.5.e). -/
def capNeg (V : C) : RibbonWord [down V, up V] [] :=
  ((.ofGenerator (.twist .pos V) : RibbonWord _ _).tensor (id [up V])).comp <|
    (.ofGenerator (.z .neg V V) : RibbonWord _ _).comp (.ofGenerator (.cap V))

end RibbonWord

variable [BraidedCategory C] [BalancedCategory C]

/-- Remove the right unit from a two-strand boundary. -/
def boundaryPairIso (a b : SignedColor C) : boundaryObject [a, b] ≅ a.object ⊗ b.object :=
  whiskerLeftIso a.object (ρ_ b.object)

/-- Evaluate an elementary event with the signs of I.(2.5.a). -/
def evalGenerator {s t : List (SignedColor C)} :
    RibbonGenerator s t → (boundaryObject s ⟶ boundaryObject t)
  | .x sign V W => (boundaryPairIso (.down V) (.down W)).hom ≫
      (match sign with | .pos => (β_ V W).hom | .neg => (β_ W V).inv) ≫
      (boundaryPairIso (.down W) (.down V)).inv
  | .z sign V W => (boundaryPairIso (.down V) (.up W)).hom ≫
      (match sign with | .pos => (β_ Wᘁ V).inv | .neg => (β_ V Wᘁ).hom) ≫
      (boundaryPairIso (.up W) (.down V)).inv
  | .twist sign V => (ρ_ V).hom ≫
      (match sign with
       | .pos => BalancedCategory.twist.hom.app V
       | .neg => BalancedCategory.twist.inv.app V) ≫ (ρ_ V).inv
  | .cup V => η_ V Vᘁ ≫ (boundaryPairIso (.down V) (.up V)).inv
  | .cap V => (boundaryPairIso (.up V) (.down V)).hom ≫ ε_ V Vᘁ
  | .coupon f => f

/-- Evaluate a typed monoidal word using composition and tensor in the target category. -/
def evalWord {s t : List (SignedColor C)} :
    RibbonWord s t → (boundaryObject s ⟶ boundaryObject t)
  | .id _ => 𝟙 _
  | .ofGenerator f => evalGenerator f
  | .comp f g => evalWord f ≫ evalWord g
  | @RibbonWord.tensor _ _ _ _ s t s' t' f g =>
      (boundaryAppendIso s s').hom ≫ (evalWord f ⊗ₘ evalWord g) ≫ (boundaryAppendIso t t').inv

/-- The events visible between two neighboring regular levels (I.3.1, I.4.3). -/
inductive SliceEvent : List (SignedColor C) → List (SignedColor C) → Type (max u v)
  | generator {s t} (f : RibbonGenerator s t) : SliceEvent s t
  | y (sign : CrossingSign) (V W : C) : SliceEvent [.up V, .down W] [.down W, .up V]
  | t (sign : CrossingSign) (V W : C) : SliceEvent [.up V, .up W] [.up W, .up V]
  | cupNeg (V : C) : SliceEvent [] [.up V, .down V]
  | capNeg (V : C) : SliceEvent [.down V, .up V] []

/-- Expand each slice in the generating family. -/
def SliceEvent.word {s t : List (SignedColor C)} : SliceEvent s t → RibbonWord s t
  | .generator f => .ofGenerator f
  | .y sign V W => .y sign V W
  | .t sign V W => .t sign V W
  | .cupNeg V => .cupNeg V
  | .capNeg V => .capNeg V

/-- Slices in increasing height, each with a single event between vertical identity strands. -/
inductive SlicedDiagram : List (SignedColor C) → List (SignedColor C) → Type (max u v)
  | vertical (s) : SlicedDiagram s s
  | step {s t u} (left right : List (SignedColor C)) (f : SliceEvent s t)
      (rest : SlicedDiagram (left ++ t ++ right) u) : SlicedDiagram (left ++ s ++ right) u

/-- Read consecutive horizontal slices from bottom to top (I.4.3). -/
def SlicedDiagram.word {s t : List (SignedColor C)} : SlicedDiagram s t → RibbonWord s t
  | .vertical s => .id s
  | .step l r f rest => (((RibbonWord.id l).tensor f.word).tensor (.id r)).comp rest.word

/-- The categorical value of a sliced diagram. -/
def evalDiagram {s t : List (SignedColor C)} (d : SlicedDiagram s t) :
    boundaryObject s ⟶ boundaryObject t := evalWord d.word

end Turaev94
