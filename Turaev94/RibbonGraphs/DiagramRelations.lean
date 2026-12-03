/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Diagram

/-!
# Turaev's relations on generating words

I.(3.2.a–h) describes the local tangle relations. Figure I.3.1 slides a
downward strand across an elementary coupon on either side of the picture
plane. Figure I.3.2 rotates the coupon through a full turn. Block twists
below expand into crossings and individual twists, including the individual
twists in a bundle of width one. Boundaries are ordered lists throughout.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory SignedColor RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

namespace RibbonWord

/-- Change the spelling of an ordered boundary by an equality of lists. -/
def castBoundary {s s' t t' : List (SignedColor C)} (hs : s = s') (ht : t = t')
    (w : RibbonWord s t) : RibbonWord s' t' := hs ▸ ht ▸ w

/-- Cross two signed strands by the positive braiding or its mirror.
For opposite directions the superscript in Figure I.2.5 changes sign. -/
def crossing (sign : CrossingSign) (a b : SignedColor C) : RibbonWord [a, b] [b, a] :=
  match a, b with
  | down V, down W => ofGenerator (.x sign V W)
  | up V, up W => t sign V W
  | down V, up W => ofGenerator (.z (match sign with | .pos => .neg | .neg => .pos) V W)
  | up V, down W => y (match sign with | .pos => .neg | .neg => .pos) V W

/-- Move the leftmost strand across an ordered block. -/
def crossRight (sign : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) :
    RibbonWord (a :: s) (s ++ [a]) :=
  match s with
  | [] => id [a]
  | b :: r => ((crossing sign a b).tensor (id r)).comp ((id [b]).tensor (crossRight sign a r))

/-- Move the rightmost strand across an ordered block. -/
def crossLeft (sign : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) :
    RibbonWord (s ++ [a]) (a :: s) :=
  match s with
  | [] => id [a]
  | b :: r => ((id [b]).tensor (crossLeft sign a r)).comp ((crossing sign b a).tensor (id r))

/-- A full twist of a single band. On an upward core its expression uses the dual mate. -/
def strandTwist (sign : CrossingSign) : (a : SignedColor C) → RibbonWord [a] [a]
  | down V => ofGenerator (.twist sign V)
  | up V =>
    ((id [up V]).tensor (ofGenerator (.cup V))).comp <|
      (((id [up V]).tensor (ofGenerator (.twist sign V))).tensor (id [up V])).comp <|
      (ofGenerator (.cap V)).tensor (id [up V])

/-- The right- or left-hand full twist of all bands in an ordered block (Figure I.3.2). -/
def fullTwist (sign : CrossingSign) (s : List (SignedColor C)) : RibbonWord s s :=
  match s with
  | [] => id []
  | a :: r => ((strandTwist sign a).tensor (fullTwist sign r)).comp <|
      (crossRight sign a r).comp (crossLeft sign a r)

end RibbonWord

/-- Reverse a crossing sign. -/
def CrossingSign.reverse : CrossingSign → CrossingSign
  | .pos => .neg
  | .neg => .pos

namespace RibbonWord

/-- The right-handed or left-handed X crossing in I.(3.1.a). -/
abbrev xCross (sign : CrossingSign) (V W : C) := ofGenerator (.x sign V W)
/-- The mixed Z crossing in I.(3.1.a). -/
abbrev zCross (sign : CrossingSign) (V W : C) := ofGenerator (.z sign V W)
/-- The twist of a downward strand. -/
abbrev twist (sign : CrossingSign) (V : C) := ofGenerator (.twist sign V)
/-- The cup corresponding to coevaluation. -/
abbrev cup (V : C) := ofGenerator (.cup V)
/-- The cap corresponding to evaluation. -/
abbrev cap (V : C) := ofGenerator (.cap V)

/-- The two three-crossing words of (3.2.a), obtained by starting on the right or left. -/
def braidTriple (startRight : Bool) (U V W : C) :
    RibbonWord [down U, down V, down W] [down W, down V, down U] :=
  if startRight then
    let a := (id [down U]).tensor (xCross .pos V W)
    let b := (xCross .pos U W).tensor (id [down V])
    let c := (id [down W]).tensor (xCross .pos U V)
    a.comp (b.comp c)
  else
    let a := (xCross .pos U V).tensor (id [down W])
    let b := (id [down V]).tensor (xCross .pos U W)
    let c := (xCross .pos V W).tensor (id [down U])
    a.comp (b.comp c)

/-- The bent band in the right-hand side of (3.2.h). -/
def doubleCurl (V : C) : RibbonWord [down V] [down V] :=
  let a := (cup V).tensor (id [down V])
  let b := (zCross .pos V V).tensor (id [down V])
  let c := (id [up V]).tensor (xCross .pos V V)
  let d := (cap V).tensor (id [down V])
  a.comp (b.comp (c.comp d))

end RibbonWord

/-- Local framed tangle relations (3.2.a)–(3.2.h). Each inverse relation has both composites. -/
inductive FundamentalRelation : {s t : List (SignedColor C)} → RibbonWord s t → RibbonWord s t → Prop
  | yangBaxter (U V W : C) : FundamentalRelation (braidTriple true U V W) (braidTriple false U V W)
  | snakeDown (V : C) : FundamentalRelation
      (((cup V).tensor (RibbonWord.id [down V])).comp ((RibbonWord.id [down V]).tensor (cap V)))
      (RibbonWord.id [down V])
  | snakeUp (V : C) : FundamentalRelation
      (((RibbonWord.id [up V]).tensor (cup V)).comp ((cap V).tensor (RibbonWord.id [up V])))
      (RibbonWord.id [up V])
  | crossPosNeg (V W : C) : FundamentalRelation ((xCross .pos V W).comp (xCross .neg W V))
      (RibbonWord.id [down V, down W])
  | crossNegPos (V W : C) : FundamentalRelation ((xCross .neg V W).comp (xCross .pos W V))
      (RibbonWord.id [down V, down W])
  | twistPosNeg (V : C) : FundamentalRelation ((twist .pos V).comp (twist .neg V))
      (RibbonWord.id [down V])
  | twistNegPos (V : C) : FundamentalRelation ((twist .neg V).comp (twist .pos V))
      (RibbonWord.id [down V])
  | slideTwist (sign : CrossingSign) (V W : C) : FundamentalRelation
      (((RibbonWord.id [down V]).tensor (twist .pos W)).comp (xCross sign V W))
      ((xCross sign V W).comp ((twist .pos W).tensor (RibbonWord.id [down V])))
  | mixedLeft (sign : CrossingSign) (V W : C) : FundamentalRelation
      ((zCross sign V W).comp (y sign.reverse W V)) (RibbonWord.id [down V, up W])
  | mixedRight (sign : CrossingSign) (V W : C) : FundamentalRelation
      ((y sign.reverse W V).comp (zCross sign V W)) (RibbonWord.id [up W, down V])
  | twistSquared (V : C) : FundamentalRelation ((twist .pos V).comp (twist .pos V)) (doubleCurl V)

/-- The two coupon slide families and the belt-twist family of I.3.4. -/
inductive CouponRelation : {s t : List (SignedColor C)} → RibbonWord s t → RibbonWord s t → Prop
  | slide {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t)
      (sign : CrossingSign) (V : C) : CouponRelation
      ((crossRight sign (down V) s).comp ((ofGenerator (.coupon f)).tensor (RibbonWord.id [down V])))
      (((RibbonWord.id [down V]).tensor (ofGenerator (.coupon f))).comp (crossRight sign (down V) t))
  | belt {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t) : CouponRelation
      ((fullTwist .neg s).comp ((ofGenerator (.coupon f)).comp (fullTwist .pos t)))
      (ofGenerator (.coupon f))

/-- Equality of words under the strict category and monoidal laws, the local tangle
relations, and (when enabled) the local coupon moves. -/
inductive WordEquiv (coupons : Bool) :
    {s t : List (SignedColor C)} → RibbonWord s t → RibbonWord s t → Prop
  | refl (f) : WordEquiv coupons f f
  | symm : WordEquiv coupons f g → WordEquiv coupons g f
  | trans : WordEquiv coupons f g → WordEquiv coupons g h → WordEquiv coupons f h
  | comp : WordEquiv coupons f f' → WordEquiv coupons g g' →
      WordEquiv coupons (f.comp g) (f'.comp g')
  | tensor : WordEquiv coupons f f' → WordEquiv coupons g g' →
      WordEquiv coupons (f.tensor g) (f'.tensor g')
  | idComp {s t : List (SignedColor C)} (f : RibbonWord s t) : WordEquiv coupons ((RibbonWord.id s).comp f) f
  | compId {s t : List (SignedColor C)} (f : RibbonWord s t) : WordEquiv coupons (f.comp (.id t)) f
  | assoc {s t u v : List (SignedColor C)} (f : RibbonWord s t) (g : RibbonWord t u) (h : RibbonWord u v) :
      WordEquiv coupons ((f.comp g).comp h) (f.comp (g.comp h))
  | tensorId (s t : List (SignedColor C)) : WordEquiv coupons
      ((RibbonWord.id s).tensor (.id t)) (.id (s ++ t))
  | interchange {s t u a b c : List (SignedColor C)} (f : RibbonWord s t) (g : RibbonWord t u)
      (h : RibbonWord a b) (k : RibbonWord b c) :
      WordEquiv coupons ((f.comp g).tensor (h.comp k)) ((f.tensor h).comp (g.tensor k))
  | tensorAssoc {a b c d s t : List (SignedColor C)} (f : RibbonWord a b) (g : RibbonWord c d) (h : RibbonWord s t) :
      WordEquiv coupons (((f.tensor g).tensor h).castBoundary (List.append_assoc ..) (List.append_assoc ..))
        (f.tensor (g.tensor h))
  | tensorUnitLeft {s t : List (SignedColor C)} (f : RibbonWord s t) : WordEquiv coupons ((RibbonWord.id []).tensor f) f
  | tensorUnitRight {s t : List (SignedColor C)} (f : RibbonWord s t) :
      WordEquiv coupons ((f.tensor (.id [])).castBoundary (List.append_nil _) (List.append_nil _)) f
  | tangle : FundamentalRelation f g → WordEquiv coupons f g
  | coupon : coupons = true → CouponRelation f g → WordEquiv coupons f g

end Turaev94
