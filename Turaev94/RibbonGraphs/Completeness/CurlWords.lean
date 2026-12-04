/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlWord
import Turaev94.RibbonGraphs.ProjectionProofs.CouponFree

/-!
# The opposite curls of Turaev I.4.7

In the drawing of Figure 4.14 each crossing has two downward branches.
The three features of each curl read a single twist of the corresponding sign.
-/

@[expose] public section

namespace Turaev94.WordEquiv

open CategoryTheory RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] {mode : Bool}

/-- A blackboard curl with two downward crossing branches reads a signed twist. -/
theorem curl_twist (σ : CrossingSign) (V : C) :
    WordEquiv mode (downwardCurl σ V) (twist σ V) := by
  have h := downwardCurl_equiv_twist σ V
  exact (WordEquiv.of_couponFree h.symm (by trivial)).symm

/-- The two opposite curls of the framed move Ω₀ cancel in either order. -/
theorem curl_comp_reverse (σ : CrossingSign) (V : C) :
    WordEquiv mode ((downwardCurl σ V).comp (downwardCurl σ.reverse V)) (.id [down V]) := by
  apply ((curl_twist σ V).comp (curl_twist σ.reverse V)).trans
  cases σ with
  | pos => exact .tangle (.twistPosNeg V)
  | neg => exact .tangle (.twistNegPos V)

end Turaev94.WordEquiv
