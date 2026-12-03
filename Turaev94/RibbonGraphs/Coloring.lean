/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
public import Turaev94.RibbonGraphs.Diagram

/-!
# Colors of embedded ribbon graphs

Turaev I.2.2 assigns an object to each directed band or annulus and a morphism to each coupon.
The domain and codomain of the morphism are determined by the actual ordered attachments and
their directions. At both free boundaries a downward strand has positive sign.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {k l : ℕ}

namespace RibbonSurface

/-- Read the color and sign of the band at a free or incident port. -/
def signedColor (G : RibbonSurface k l) (colors : Fin G.bands → C)
    (p : Port k l G.coupons G.arity) : SignedColor C :=
  let (b, e) := G.ends.symm p
  let away := decide ((G.band b).start = e)
  let positive := match p with
    | .input _ | .coupon _ .top _ => !away
    | .output _ | .coupon _ .bottom _ => away
  if positive then .down (colors b) else .up (colors b)

/-- The ordered signed colors along one base of a coupon. -/
def couponBoundary (G : RibbonSurface k l) (colors : Fin G.bands → C)
    (q : Fin G.coupons) (e : Base) : List (SignedColor C) :=
  List.ofFn fun i ↦ G.signedColor colors (.coupon q e i)

end RibbonSurface

/-- A geometric ribbon presentation whose bands and annuli carry objects and whose coupons
carry morphisms with the source and target determined by the directed incident bands. -/
structure ColoredRibbonSurface (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (s t : List (SignedColor C)) where
  surface : RibbonSurface s.length t.length
  bandColor : Fin surface.bands → C
  annulusColor : Fin surface.annuli → C
  input_colors : ∀ i : Fin s.length, surface.signedColor bandColor (.input i) = s[i]
  output_colors : ∀ j : Fin t.length, surface.signedColor bandColor (.output j) = t[j]
  couponColor : ∀ q, boundaryObject (surface.couponBoundary bandColor q .bottom) ⟶
    boundaryObject (surface.couponBoundary bandColor q .top)

/-- The coupon-free geometric presentations of colored ribbon tangles of I.2.3. -/
abbrev ColoredRibbonTangle (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (s t : List (SignedColor C)) :=
  {G : ColoredRibbonSurface C s t // G.surface.coupons = 0}

end Turaev94.RibbonGraphs
