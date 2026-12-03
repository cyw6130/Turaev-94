/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CouponFree
public import Turaev94.RibbonGraphs.ProjectionProofs.CutEvolution
public import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices
public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsRepresentative
public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseCrossings
public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseProjection

/-!
# Assembling generic horizontal slices

Matching the boundary colors and every intervening cut gives a dependent sequence of
slices. This assembly applies also to an event-free diagram. The elementary coupon
provides a single-event representative for every choice of its lower and upper colors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Glue an ordered list along its actual signed cuts, including the two exterior cuts. -/
theorem exists_slices_of_matching_cuts {a b : List (SignedColor C)} (L : List (HorizontalSlice D))
    (hm : a :: L.map HorizontalSlice.top = L.map HorizontalSlice.bottom ++ [b]) :
    ∃ v : Slices D a b, v.events = L.map (fun S ↦ S.feature.event) := by
  induction L generalizing a with
  | nil =>
    obtain rfl : a = b := (List.cons.inj hm).1
    exact ⟨.vertical _,rfl⟩
  | cons S L ih =>
    obtain ⟨rfl, h⟩ := List.cons.inj hm
    obtain ⟨v,hv⟩ := ih h
    exact ⟨.step S v, congrArg (S.feature.event :: ·) hv⟩

/-- A generic list covering the geometric events gives a complete slicing once the
successive top and bottom cuts agree. -/
theorem nonempty_slicedProjection_of_matching_cuts (hg : D.IsGeneric)
    (L : List (HorizontalSlice D))
    (hc : ∀ e : Event G, e ∈ L.map (fun S ↦ S.feature.event) ↔ e.Occurs)
    (ho : L.Pairwise fun S T ↦ S.feature.event.upper D < T.feature.event.lower D)
    (hm : s :: L.map HorizontalSlice.top = L.map HorizontalSlice.bottom ++ [t]) :
    Nonempty D.SlicedProjection := by
  obtain ⟨v,hv⟩ := exists_slices_of_matching_cuts L hm
  exact ⟨⟨hg,v,fun e ↦ hv ▸ hc e,hv ▸ List.pairwise_map.mpr ho⟩⟩

/-- The elementary coupon admits a sliced realization for every morphism, also with
empty input or output. -/
theorem exists_slicedProjection_elementaryCoupon (f : boundaryObject s ⟶ boundaryObject t) :
    ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H) (d : D.SlicedProjection),
      d.realization = (ElementaryCoupon.coloredSurface s t f).isotopyClass :=
  ⟨_,_,ElementaryCoupon.slicedProjection f,rfl⟩

end Turaev94.RibbonGraphs.StandardProjection
