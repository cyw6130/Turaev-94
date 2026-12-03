/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CrossingProjection
public import Turaev94.RibbonGraphs.RealizationProofs.SingleSlice
public import Turaev94.RibbonGraphs.Category

/-!
# Reading an elementary crossing

The two centers project to the same point and exhaust its horizontal fiber. The slopes
and directed colors at these centers determine the local crossing word for all four
choices of strand directions.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Crossing

open CategoryTheory Set StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (d : ℝ) (hd : d ≠ 0) (a b : SignedColor C)

theorem regularColor_center (i : Fin 2) (hr) :
    regularColor (crossingTangle d hd a b).val (center d hd a b i) hr = if i = 0 then a else b := by
  unfold regularColor
  rw [tangent_center]
  change (if 0 < (if strandStart (if i = 0 then a else b) = .bottom then (1:ℝ) else -1) * 1
    then SignedColor.up (RibbonGraphs.strandColor (if i = 0 then a else b))
    else SignedColor.down (RibbonGraphs.strandColor (if i = 0 then a else b))) = _
  generalize (if i = 0 then a else b) = c
  cases c <;> norm_num [strandStart, RibbonGraphs.strandColor]

/-- The geometric sign of the crossing, before adjusting for the directions of the bands. -/
def signOfDepth (d : ℝ) : CrossingSign := if 0 < d then .pos else .neg

theorem feature_read :
    (feature d hd a b).read = ⟨[a,b], [b,a], RibbonWord.crossing (signOfDepth d) a b⟩ := by
  unfold feature LocalFeature.read
  dsimp only
  erw [regularColor_center d hd a b (overIndex d), regularColor_center d hd a b (underIndex d)]
  simp only [tangent_center]
  by_cases h : 0 < d
  · rw [show overIndex d = 0 from ite_eq_left h, show underIndex d = 1 from ite_eq_left h,
      show signOfDepth d = .pos from ite_eq_left h]
    norm_num
    rfl
  · rw [show overIndex d = 1 from ite_eq_right h, show underIndex d = 0 from ite_eq_right h,
      show signOfDepth d = .neg from ite_eq_right h]
    norm_num
    rfl

theorem feature_context (p : (crossingTangle d hd a b).val.surface.CorePoint)
    (hz : ((crossingTangle d hd a b).val.surface.location p).2 =
      (((feature d hd a b).event.lower (projection d hd a b)) +
        ((feature d hd a b).event.upper (projection d hd a b))) / 2) :
    ((crossingTangle d hd a b).val.surface.location p).1 ∈
      Icc ((feature d hd a b).event.left (projection d hd a b))
        ((feature d hd a b).event.right (projection d hd a b)) := by
  dsimp only [feature, LocalFeature.event, Event.lower, Event.upper, Event.left, Event.right] at hz ⊢
  rw [location_center] at hz ⊢
  obtain ⟨i | x, z⟩ := p
  · change ((crossingTangle d hd a b).val.surface.projectedCore (.inl i) z.val).2 = _ at hz
    erw [projectedCore_eq d hd a b i] at hz
    have hm : z.val = 1/2 := by norm_num at hz ⊢; exact hz
    change ((crossingTangle d hd a b).val.surface.projectedCore (.inl i) z.val).1 ∈ _
    rw [hm]
    exact (congrArg Prod.fst (location_center d hd a b i)) ▸ Set.left_mem_Icc.mpr le_rfl
  · exact x.elim0

/-- The single crossing slice, with the actual lists of boundary colors. -/
def slicing : SlicedProjection (projection d hd a b) :=
  .ofSingleRead (projection_isGeneric d hd a b) (feature d hd a b) (feature_context d hd a b)
    (event_eq_crossing d hd a b) _ (feature_read d hd a b)

theorem slicing_readWord (mode : Bool) : WordEquiv mode (slicing d hd a b).readWord
    (RibbonWord.crossing (signOfDepth d) a b) :=
  SlicedProjection.ofSingleRead_readWord mode _ _ _ _ _ _

theorem realizes_crossing :
    (RibbonWord.crossing (signOfDepth d) a b).Realizes (crossingTangle d hd a b).val.isotopyClass :=
  ⟨_, projection d hd a b, slicing d hd a b, rfl, slicing_readWord d hd a b true⟩

end

end Turaev94.RibbonGraphs.Crossing
