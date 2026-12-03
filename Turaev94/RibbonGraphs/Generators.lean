/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Bend
public import Turaev94.RibbonGraphs.Coupon
public import Turaev94.RibbonGraphs.Twist

/-!
# Embedded representatives of the monoidal generators

The positive `X` carries the initially left strand over the initially right strand. Reversing
one core changes the oriented crossing sign, so positive `Z` uses the opposite depth
(I.2.3, I.(2.5.a)). The standard coevaluation goes from the left upper end of the cup to
the right, while the standard evaluation goes from the left lower end of the cap to the right.
-/

@[expose] public section

namespace Turaev94.RibbonGenerator

open CategoryTheory RibbonGraphs

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)}

/-- The smooth colored surface representing one elementary event in I.(3.1.a) or one
elementary coupon in I.2.2. -/
noncomputable def geometricRepresentative : RibbonGenerator s t → ColoredRibbonSurface C s t
  | .x .pos V W => (crossingTangle 1 one_ne_zero (.down V) (.down W)).val
  | .x .neg V W => (crossingTangle (-1) (neg_ne_zero.mpr one_ne_zero) (.down V) (.down W)).val
  | .z .pos V W => (crossingTangle (-1) (neg_ne_zero.mpr one_ne_zero) (.down V) (.up W)).val
  | .z .neg V W => (crossingTangle 1 one_ne_zero (.down V) (.up W)).val
  | .twist .pos V => (Twist.coloredTangle 1 (.down V)).val
  | .twist .neg V => (Twist.coloredTangle (-1) (.down V)).val
  | .cup V => (Bend.coloredCup V .bottom).val
  | .cap V => (Bend.coloredCap V .top).val
  | .coupon f => ElementaryCoupon.coloredSurface _ _ f

end Turaev94.RibbonGenerator

namespace Turaev94.SliceEvent

open CategoryTheory RibbonGraphs

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)}

/-- The geometric elementary ribbon graph at a sliced event, including both versions of
each crossing and each orientation of a local extremum. -/
noncomputable def geometricRepresentative : SliceEvent s t → ColoredRibbonSurface C s t
  | .generator g => g.geometricRepresentative
  | .y .pos V W => (crossingTangle (-1) (neg_ne_zero.mpr one_ne_zero) (.up V) (.down W)).val
  | .y .neg V W => (crossingTangle 1 one_ne_zero (.up V) (.down W)).val
  | .t .pos V W => (crossingTangle 1 one_ne_zero (.up V) (.up W)).val
  | .t .neg V W => (crossingTangle (-1) (neg_ne_zero.mpr one_ne_zero) (.up V) (.up W)).val
  | .cupNeg V => (Bend.coloredCup V .top).val
  | .capNeg V => (Bend.coloredCap V .bottom).val

@[simp]
theorem geometricRepresentative_generator (g : RibbonGenerator s t) :
    (generator g).geometricRepresentative = g.geometricRepresentative := rfl

end Turaev94.SliceEvent
