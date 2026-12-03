/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Generators
public import Turaev94.RibbonGraphs.Category
import Turaev94.RibbonGraphs.OperatorProofs.BendSlicing
import Turaev94.RibbonGraphs.OperatorProofs.Crossing

/-!
# Identification of all elementary slice representatives
-/

@[expose] public section

namespace Turaev94.OperatorProofs

open RibbonGraphs CategoryTheory StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

namespace BendChart

private theorem cup_trace (V : C) (i : Fin (reparamColored (Bend.coloredCup V .top).val).surface.bands)
    (t : ℝ) : (reparamColored (Bend.coloredCup V .top).val).surface.projectedCore (.inl i) t =
      (3/2 + (119/100)*(1/2)*(2*t-1), coreHeight (119/100) 1 t) := by
  change picture ((reparamBand (Bend.band 1 1 one_ne_zero .top)).param (1/2,t)) = _
  rw [core_param]
  dsimp [picture, coreHeight, depth]
  congr 1 <;> ring

private theorem cap_trace (V : C) (i : Fin (reparamColored (Bend.coloredCap V .bottom).val).surface.bands)
    (t : ℝ) : (reparamColored (Bend.coloredCap V .bottom).val).surface.projectedCore (.inl i) t =
      (3/2 + (-119/100)*(1/2)*(2*t-1), coreHeight (-119/100) 0 t) := by
  change picture ((reparamBand (Bend.band (-1) 0 (neg_ne_zero.mpr one_ne_zero) .bottom)).param (1/2,t)) = _
  rw [core_param]
  dsimp [picture, coreHeight, depth]
  congr 1 <;> ring

private theorem cup_read (V : C) :
    (feature (cup_trace V) (by norm_num) (0 : Fin 1)).read = ⟨_,_,RibbonWord.cupNeg V⟩ := by
  unfold feature
  rw [dite_eq_left (by norm_num : 0 < (119/100 : ℝ))]
  dsimp only [LocalFeature.read]
  have ht := congrArg Prod.fst (tangent_eq (cup_trace V) (0 : Fin 1) ⟨1/2, by norm_num⟩)
  have hd : (reparamColored (Bend.coloredCup V .top).val).surface.direction (.inl (0 : Fin 1)) = -1 := rfl
  have neg : ¬ 0 < (reparamColored (Bend.coloredCup V .top).val).surface.direction (.inl (0 : Fin 1)) *
      ((reparamColored (Bend.coloredCup V .top).val).surface.tangent (center (0 : Fin 1))).1 := by
    erw [hd, ht]
    norm_num
  erw [ite_eq_right neg]
  rfl

private theorem cap_read (V : C) :
    (feature (cap_trace V) (by norm_num) (0 : Fin 1)).read = ⟨_,_,RibbonWord.capNeg V⟩ := by
  unfold feature
  rw [dite_eq_right (by norm_num : ¬ 0 < (-119/100 : ℝ))]
  dsimp only [LocalFeature.read]
  have ht := congrArg Prod.fst (tangent_eq (cap_trace V) (0 : Fin 1) ⟨1/2, by norm_num⟩)
  have hd : (reparamColored (Bend.coloredCap V .bottom).val).surface.direction (.inl (0 : Fin 1)) = 1 := rfl
  have neg : ¬ 0 < (reparamColored (Bend.coloredCap V .bottom).val).surface.direction (.inl (0 : Fin 1)) *
      ((reparamColored (Bend.coloredCap V .bottom).val).surface.tangent (center (0 : Fin 1))).1 := by
    erw [hd, ht]
    norm_num
  erw [ite_eq_right neg]
  rfl

theorem realizes_cupNeg (V : C) :
    (RibbonWord.cupNeg V).Realizes (Bend.coloredCup V .top).val.isotopyClass := by
  rw [← reparam_isotopyClass (Bend.coloredCup V .top).val]
  have hf : (119/100 : ℝ) ≠ 0 := by norm_num
  exact realizes_of_single_event
    (projection_isGeneric (cup_trace V) hf (0 : Fin 1) rfl rfl rfl (fun _ => reparam_blackboard 1 1 one_ne_zero .top))
    _ (feature_context (cup_trace V) hf (0 : Fin 1) rfl) (event_eq_extremum (cup_trace V) hf (0 : Fin 1) rfl rfl rfl)
    _ (cup_read V)

theorem realizes_capNeg (V : C) :
    (RibbonWord.capNeg V).Realizes (Bend.coloredCap V .bottom).val.isotopyClass := by
  rw [← reparam_isotopyClass (Bend.coloredCap V .bottom).val]
  have hf : (-119/100 : ℝ) ≠ 0 := by norm_num
  exact realizes_of_single_event
    (projection_isGeneric (cap_trace V) hf (0 : Fin 1) rfl rfl rfl
      (fun _ => reparam_blackboard (-1) 0 (neg_ne_zero.mpr one_ne_zero) .bottom))
    _ (feature_context (cap_trace V) hf (0 : Fin 1) rfl) (event_eq_extremum (cap_trace V) hf (0 : Fin 1) rfl rfl rfl)
    _ (cap_read V)

end BendChart

/-- All geometric slice representatives, including the four derived crossing events
and the two oppositely directed bends, represent their expanded words. -/
theorem realizes_sliceEvent (generators : ∀ (s t : List (SignedColor C)) (e : RibbonGenerator s t),
    (RibbonWord.ofGenerator e).Realizes e.geometricRepresentative.isotopyClass)
    {s t : List (SignedColor C)} (e : SliceEvent s t) : e.word.Realizes e.geometricRepresentative.isotopyClass := by
  have positive (a b : SignedColor C) : (RibbonWord.crossing .pos a b).Realizes
      (crossingTangle 1 one_ne_zero a b).val.isotopyClass := by
    simpa only [Crossing.signOfDepth, ite_eq_left zero_lt_one] using
      Crossing.realizes_crossing 1 one_ne_zero a b
  have negative (a b : SignedColor C) : (RibbonWord.crossing .neg a b).Realizes
      (crossingTangle (-1) (neg_ne_zero.mpr one_ne_zero) a b).val.isotopyClass := by
    simpa only [Crossing.signOfDepth, ite_eq_right (by norm_num : ¬ 0 < (-1:ℝ))] using
      Crossing.realizes_crossing (-1) (neg_ne_zero.mpr one_ne_zero) a b
  cases e with
  | generator g => exact generators _ _ g
  | y sign V W =>
    cases sign with
    | pos => exact negative (.up V) (.down W)
    | neg => exact positive (.up V) (.down W)
  | t sign V W =>
    cases sign with
    | pos => exact positive (.up V) (.up W)
    | neg => exact negative (.up V) (.up W)
  | cupNeg V => exact BendChart.realizes_cupNeg V
  | capNeg V => exact BendChart.realizes_capNeg V

end Turaev94.OperatorProofs
