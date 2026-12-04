/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelCuts
public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelReading
public import Turaev94.RibbonGraphs.Soundness.WordSoundness

/-!
# Soundness of the coupon slide under reconstruction

The lower drawing crosses the input comb before the coupon. The upper
drawing crosses the output comb after the coupon. The complete readings
represent the two words of the slide for either choice of crossing sign.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open CategoryTheory StandardProjection RibbonWord SlicedDiagram

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (a : SignedColor C) {s t : List (SignedColor C)} (early : Bool) (i : CrossingSign)
variable (f : boundaryObject s ⟶ boundaryObject t)

def crossingEvents : List (Event (coloredSurface a s t early i f)) :=
  List.ofFn fun j ↦ (feature a early i f j).event

private theorem exists_comb :
    ∃ d : Slices (projection a early i f) (a :: combColors s t early) (combColors s t early ++ [a]),
      d.events = crossingEvents a early i f ∧ WordEquiv false d.readWord (crossRight i a (combColors s t early)) := by
  let slots := List.finRange (if early then s.length else t.length)
  obtain ⟨d,he,hw⟩ := exists_crossing_block (D := projection a early i f) a i (toothColor s t early)
    (fun j ↦ (feature a early i f j).event) slots (by
      intro L j R split
      obtain ⟨S,h,hl,hr⟩ := exists_crossing_slice a early i f j L R split
      exact ⟨S,congrArg LocalFeature.event h,hl,hr,(congrArg LocalFeature.read h).trans (feature_read ..)⟩)
  have h : slots.map (toothColor s t early) = combColors s t early :=
    List.ofFn_eq_map.symm.trans (ofFn_toothColor ..)
  have transport (b : List (SignedColor C)) (hb : slots.map (toothColor s t early) = b) :
      ∃ d : Slices (projection a early i f) (a :: b) (b ++ [a]), d.events = crossingEvents a early i f ∧
        WordEquiv false d.readWord (crossRight i a b) := by
    subst b
    exact ⟨d,he.trans List.ofFn_eq_map.symm,hw⟩
  exact transport _ h

private theorem exists_early_coupon :
    ∃ d : Slices (projection a true i f) (s ++ [a]) (t ++ [a]), d.events = [.coupon (0 : Fin 1)] ∧
      WordEquiv false d.readWord ((RibbonWord.ofGenerator (.coupon f)).tensor (.id [a])) := by
  obtain ⟨S,hs,hl,hr⟩ := exists_coupon_slice a true i f
  obtain ⟨d,he,hw⟩ := Slices.exists_step_read S [] [a] (RibbonWord.ofGenerator (.coupon f)) hl hr
    ((congrArg LocalFeature.read hs).trans (coupon_feature_read ..)) (.vertical _)
  refine ⟨d,he.trans (congrArg (fun k ↦ [LocalFeature.event k]) hs),?_⟩
  rw [hw]
  exact (WordEquiv.compId _).trans (.tensor (.tensorUnitLeft _) (.refl _))

private theorem exists_late_coupon :
    ∃ d : Slices (projection a false i f) (a::s) (a::t), d.events = [.coupon (0 : Fin 1)] ∧
      WordEquiv false d.readWord ((RibbonWord.id [a]).tensor (RibbonWord.ofGenerator (.coupon f))) := by
  obtain ⟨S,hs,hl,hr⟩ := exists_coupon_slice a false i f
  obtain ⟨d,he,hw⟩ := Slices.exists_step_read S [a] [] (RibbonWord.ofGenerator (.coupon f)) hl hr
    ((congrArg LocalFeature.read hs).trans (coupon_feature_read ..)) (.vertical _)
  refine ⟨d.castBoundary (List.append_nil _) (List.append_nil _),
    (Slices.events_castBoundary ..).trans (he.trans (congrArg (fun k ↦ [LocalFeature.event k]) hs)),?_⟩
  apply Related.equiv
  refine (Slices.related_castBoundary ..).trans ?_
  rw [hw]
  exact (Related.mk (.compId _)).trans (related_right_unit _)

private theorem ordered_crossings :
    (crossingEvents a early i f).Pairwise fun p q ↦ p.upper (projection a early i f) < q.lower (projection a early i f) := by
  rw [crossingEvents,List.ofFn_eq_map,List.pairwise_map]
  exact (List.pairwise_lt_finRange _).imp fun {j k} h ↦
    ((feature_position a early i f j).2.1).trans_lt ((level_strictMono _ _ early h).trans_eq (feature_position a early i f k).1.symm)

private theorem mem_crossingEvents (e : Event (coloredSurface a s t early i f)) :
    e ∈ crossingEvents a early i f ↔ ∃ j, e = (feature a early i f j).event := by
  simp [crossingEvents,List.mem_ofFn,eq_comm]

/-- A complete reading when the passing strand crosses below the coupon. -/
theorem exists_early_slicing :
    ∃ d : (projection a true i f).SlicedProjection, WordEquiv false d.readWord
      ((crossRight i a s).comp ((RibbonWord.ofGenerator (.coupon f)).tensor (.id [a]))) := by
  obtain ⟨b,hb,wb⟩ := exists_comb a true i f
  obtain ⟨c,hc,wc⟩ := exists_early_coupon a i f
  let n : Slices (projection a true i f) (a::s) (t++[a]) := b.append c
  have ev : n.events = crossingEvents a true i f ++ [.coupon (0 : Fin 1)] :=
    (Slices.events_append ..).trans (congrArg₂ List.append hb hc)
  refine ⟨⟨isGeneric ..,n,?_,?_⟩,(b.append_readWord c).trans (.comp wb wc)⟩
  · intro e
    erw [ev,List.mem_append,List.mem_singleton,mem_crossingEvents,occurs_iff,or_comm]
  · erw [ev,List.pairwise_append]
    refine ⟨ordered_crossings ..,by simp,?_⟩
    intro p hp q hq
    obtain ⟨j,rfl⟩ := (mem_crossingEvents ..).mp hp
    obtain rfl := List.mem_singleton.mp hq
    exact crossing_coupon_order a true i f j

/-- A complete reading when the passing strand crosses above the coupon. -/
theorem exists_late_slicing :
    ∃ d : (projection a false i f).SlicedProjection, WordEquiv false d.readWord
      (((RibbonWord.id [a]).tensor (RibbonWord.ofGenerator (.coupon f))).comp (crossRight i a t)) := by
  obtain ⟨c,hc,wc⟩ := exists_late_coupon a i f
  obtain ⟨b,hb,wb⟩ := exists_comb a false i f
  let n : Slices (projection a false i f) (a::s) (t++[a]) := c.append b
  have ev : n.events = Event.coupon (0 : Fin 1) :: crossingEvents a false i f :=
    (Slices.events_append ..).trans (congrArg₂ List.append hc hb)
  refine ⟨⟨isGeneric ..,n,?_,?_⟩,(c.append_readWord b).trans (.comp wc wb)⟩
  · intro e
    erw [ev,List.mem_cons,mem_crossingEvents,occurs_iff]
  · erw [ev,List.pairwise_cons]
    refine ⟨?_,ordered_crossings ..⟩
    intro p hp
    obtain ⟨j,rfl⟩ := (mem_crossingEvents ..).mp hp
    exact crossing_coupon_order a false i f j

/-- Reconstruction on complete readings takes the two words of the coupon slide
to the same geometric morphism for every signed passing strand. -/
theorem evalInGeom_slide_of_reconstruction (M : RibbonGraphCategoryData C)
    (h : ∀ {s t} {G : ColoredRibbonSurface C s t} {P : StandardProjection G} (d : P.SlicedProjection),
      cast (M.same s t).symm d.realization = M.evalInGeom d.readWord) :
    M.evalInGeom ((crossRight i a s).comp ((RibbonWord.ofGenerator (.coupon f)).tensor (.id [a]))) =
      M.evalInGeom (((RibbonWord.id [a]).tensor (RibbonWord.ofGenerator (.coupon f))).comp (crossRight i a t)) := by
  obtain ⟨d,hd⟩ := exists_early_slicing a i f
  obtain ⟨e,he⟩ := exists_late_slicing a i f
  have eq : d.realization = e.realization := (ambientIsotopic a i f).isotopyClass_eq
  have moves := MoveReconstructions.of_reconstruction M h
  exact (evalInGeom_eq_of_tangle_equiv_of_moveReconstructions M moves hd).symm.trans <|
    (h d).symm.trans <| (congrArg (cast (M.same _ _).symm) eq).trans <| (h e).trans <|
    evalInGeom_eq_of_tangle_equiv_of_moveReconstructions M moves he

end Turaev94.RibbonGraphs.CouponSlide
