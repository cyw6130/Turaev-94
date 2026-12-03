/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Generators
public import Turaev94.RibbonGraphs.RealizationProofs.Coupon
public import Turaev94.RibbonGraphs.RealizationProofs.Crossing
public import Turaev94.RibbonGraphs.RealizationProofs.Tangle

/-!
# Elementary realization witnesses at the prescribed boundaries

For the two signed crossing generators and the coupon generator the witnesses use the
embedded generator representatives of I.3.1. The crossing witnesses also give the tangle
realization with coupon moves disabled.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

theorem _root_.Turaev94.RibbonWord.realizes_id (s : List (SignedColor C)) :
    (RibbonWord.id s).Realizes (verticalTangle s).val.isotopyClass :=
  ⟨_, verticalProjection s, verticalSlicing s, rfl, .refl _⟩

namespace Crossing

/-- The positive crossing has depth one and its mirror has depth minus one. -/
def signedDepth : CrossingSign → ℝ
  | .pos => 1
  | .neg => -1

theorem signedDepth_ne_zero (sign : CrossingSign) : signedDepth sign ≠ 0 := by
  cases sign <;> norm_num [signedDepth]

theorem signOfDepth_signedDepth (sign : CrossingSign) : signOfDepth (signedDepth sign) = sign := by
  cases sign <;> norm_num [signOfDepth, signedDepth]

/-- A signed crossing of arbitrary directed strands as a coupon-free realization. -/
theorem realizesTangle_crossing (sign : CrossingSign) (a b : SignedColor C) :
    (RibbonWord.crossing sign a b).RealizesTangle
      (Quotient.mk _ (crossingTangle (signedDepth sign) (signedDepth_ne_zero sign) a b)) := by
  refine ⟨_, projection _ _ a b, slicing _ _ a b, rfl, ?_⟩
  simpa only [signOfDepth_signedDepth] using
    slicing_readWord _ (signedDepth_ne_zero sign) a b false

/-- Realization of either sign of the downward-downward generator. -/
theorem realizes_x (sign : CrossingSign) (V W : C) :
    (RibbonWord.xCross sign V W).Realizes (RibbonGenerator.x sign V W).geometricRepresentative.isotopyClass := by
  have h := (RibbonWord.realizesTangle_iff _ _).mp (realizesTangle_crossing sign (.down V) (.down W))
  cases sign <;> exact h

/-- Reversing one strand reverses the geometric depth sign of the mixed generator. -/
theorem realizes_z (sign : CrossingSign) (V W : C) :
    (RibbonWord.zCross sign V W).Realizes (RibbonGenerator.z sign V W).geometricRepresentative.isotopyClass := by
  have h := (RibbonWord.realizesTangle_iff _ _).mp
    (realizesTangle_crossing sign.reverse (.down V) (.up W))
  cases sign <;> exact h

end Crossing

end

end Turaev94.RibbonGraphs
