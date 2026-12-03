/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CouponCuts
public import Turaev94.RibbonGraphs.ProjectionProofs.ExtremaCuts
public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsPrepared
public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsCrossings
import Turaev94.RibbonGraphs.ProjectionProofs.CouponFree

/-!
# Complete slicings of Morse standard projections

The two cuts of each crossing, extremum and coupon agree with the typed
boundaries of the local word. Gluing those cuts gives the word of the actual
isotopic representative and preserves coupon-freeness for tangles.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {H : ColoredRibbonSurface C s t} {D : StandardProjection H}

/-- A generic graph diagram admits a complete slicing, including both free
collars and every coupon base. -/
theorem IsGeneric.nonempty_slicedProjection (hg : D.IsGeneric) : Nonempty D.SlicedProjection := by
  apply hg.nonempty_slicedProjection_of_one_sided_cuts
  intro S side
  cases he : S.feature.event with
  | crossing p q =>
    have cuts := hg.eventually_exists_cutContext_crossing S he side
    cases side <;> simpa only [Base.select,he,Event.lower,Event.upper] using cuts
  | minimum p =>
    have cuts := hg.eventually_exists_cutContext_extremum S (.inl he) side
    cases side <;> simpa only [Base.select,he,Event.lower,Event.upper] using cuts
  | maximum p =>
    have cuts := hg.eventually_exists_cutContext_extremum S (.inr he) side
    cases side <;> simpa only [Base.select,he,Event.lower,Event.upper] using cuts
  | coupon q =>
    have cuts := hg.eventually_exists_cutContext_coupon S he side
    cases side <;> simpa only [Base.select,he,Event.lower,Event.upper,CouponFrame.baseHeight] using cuts

/-- Every standard projection with only interior nondegenerate height critical
points admits a slicing after a collar-fixing ambient isotopy. Both the moved
surface and the read word are coupon-free when the original surface is. -/
theorem exists_slicedProjection_of_morseStandardProjection (D : StandardProjection H)
    (morse : ∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 →
      H.surface.InteriorParameter p ∧ deriv (deriv (H.surface.heightFunction p.1)) p.2.val ≠ 0) :
    ∃ (H' : ColoredRibbonSurface C s t) (D' : StandardProjection H') (d : D'.SlicedProjection),
      d.realization = H.isotopyClass ∧ (H.surface.coupons = 0 →
        H'.surface.coupons = 0 ∧ d.readWord.CouponFree) := by
  obtain ⟨K,E,classEq,hm,reg⟩ := D.exists_height_regular_crossings_of_morse morse
  obtain ⟨H',D',moved,hg⟩ := E.exists_isGeneric_of_regular_morse hm reg
  obtain ⟨d⟩ := hg.nonempty_slicedProjection
  have eq : d.realization = H.isotopyClass := moved.trans classEq
  refine ⟨H',D',d,eq,fun free ↦ ?_⟩
  have noCoupons := d.coupons_eq_zero_of_realization_eq ⟨H,free⟩ eq
  exact ⟨noCoupons,d.slices.couponFree_readWord noCoupons⟩

end Turaev94.RibbonGraphs.StandardProjection
