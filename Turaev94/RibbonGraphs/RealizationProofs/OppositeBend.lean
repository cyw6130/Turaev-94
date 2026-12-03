/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Bend

/-!
# The two oppositely directed bend events

Reversing the core direction leaves the embedded extremum unchanged. The complete
slicing then reads the opposite cup or cap of Turaev I.2.5.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.QuadraticBend

open CategoryTheory Set StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

def coloredCupNeg (V : C) : ColoredRibbonTangle C [] [.up V, .down V] :=
  ⟨{ (Bend.coloredCup V .top).val with surface := cupSurface .top }, rfl⟩

def coloredCapNeg (V : C) : ColoredRibbonTangle C [.down V, .up V] [] :=
  ⟨{ (Bend.coloredCap V .bottom).val with surface := capSurface .bottom }, rfl⟩

theorem cupNeg_chart (V : C) (i : Fin (coloredCupNeg V).val.surface.bands) :
    ((coloredCupNeg V).val.surface.band i).param = point 1 1 := rfl

theorem capNeg_chart (V : C) (i : Fin (coloredCapNeg V).val.surface.bands) :
    ((coloredCapNeg V).val.surface.band i).param = point (-1) 0 := rfl

def cupNegProjection (V : C) : StandardProjection (coloredCupNeg V).val :=
  projection (cupNeg_chart V) one_ne_zero rfl rfl

def capNegProjection (V : C) : StandardProjection (coloredCapNeg V).val :=
  projection (capNeg_chart V) (neg_ne_zero.mpr one_ne_zero) rfl rfl

theorem cupNeg_feature_read (V : C) :
    (feature (cupNeg_chart V) one_ne_zero (0 : Fin 1)).read = ⟨_, _, RibbonWord.cupNeg V⟩ := by
  unfold feature
  erw [dite_eq_left (zero_lt_one : (0:ℝ) < 1)]
  dsimp only [LocalFeature.read]
  have ht := tangent_eq (cupNeg_chart V) (0 : Fin 1) (⟨1/2, by norm_num⟩)
  have hv := congrArg Prod.fst ht
  change ((coloredCupNeg V).val.surface.tangent (center (0 : Fin 1))).1 =
    1*(1/2)*deriv horizontal (1/2) at hv
  have hd : (coloredCupNeg V).val.surface.direction (.inl (0 : Fin 1)) = -1 := rfl
  have hp : ¬ 0 < (coloredCupNeg V).val.surface.direction (.inl (0 : Fin 1)) *
      ((coloredCupNeg V).val.surface.tangent (center (0 : Fin 1))).1 := by
    rw [hd,hv,hasDerivAt_horizontal_half.deriv]
    norm_num
  erw [ite_eq_right hp]
  rfl

theorem capNeg_feature_read (V : C) :
    (feature (capNeg_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1)).read =
      ⟨_, _, RibbonWord.capNeg V⟩ := by
  unfold feature
  erw [dite_eq_right (by norm_num : ¬0 < (-1:ℝ))]
  dsimp only [LocalFeature.read]
  have ht := tangent_eq (capNeg_chart V) (0 : Fin 1) (⟨1/2, by norm_num⟩)
  have hv := congrArg Prod.fst ht
  change ((coloredCapNeg V).val.surface.tangent (center (0 : Fin 1))).1 =
    (-1)*(1/2)*deriv horizontal (1/2) at hv
  have hd : (coloredCapNeg V).val.surface.direction (.inl (0 : Fin 1)) = 1 := rfl
  have hp : ¬ 0 < (coloredCapNeg V).val.surface.direction (.inl (0 : Fin 1)) *
      ((coloredCapNeg V).val.surface.tangent (center (0 : Fin 1))).1 := by
    rw [hd,hv,hasDerivAt_horizontal_half.deriv]
    norm_num
  erw [ite_eq_right hp]
  rfl

/-- The unique slice through the minimum of the positive cup. -/
def cupNegSlicing (V : C) : SlicedProjection (cupNegProjection V) :=
  .ofSingleRead (projection_isGeneric (cupNeg_chart V) one_ne_zero (0 : Fin 1) rfl rfl rfl)
    _ (feature_context (cupNeg_chart V) one_ne_zero (0 : Fin 1) rfl)
    (event_eq_extremum (cupNeg_chart V) one_ne_zero (0 : Fin 1) rfl rfl rfl) _ (cupNeg_feature_read V)

/-- The unique slice through the maximum of the positive cap. -/
def capNegSlicing (V : C) : SlicedProjection (capNegProjection V) :=
  .ofSingleRead (projection_isGeneric (capNeg_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1) rfl rfl rfl)
    _ (feature_context (capNeg_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1) rfl)
    (event_eq_extremum (capNeg_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1) rfl rfl rfl)
    _ (capNeg_feature_read V)

theorem cupNegSlicing_readWord (V : C) (mode : Bool) :
    WordEquiv mode (cupNegSlicing V).readWord (RibbonWord.cupNeg V) :=
  SlicedProjection.ofSingleRead_readWord mode _ _ _ _ _ _

theorem capNegSlicing_readWord (V : C) (mode : Bool) :
    WordEquiv mode (capNegSlicing V).readWord (RibbonWord.capNeg V) :=
  SlicedProjection.ofSingleRead_readWord mode _ _ _ _ _ _

theorem realizesTangle_cupNeg (V : C) :
    (RibbonWord.cupNeg V).RealizesTangle (Quotient.mk _ (coloredCupNeg V)) :=
  ⟨_, cupNegProjection V, cupNegSlicing V, rfl, cupNegSlicing_readWord V false⟩

theorem realizesTangle_capNeg (V : C) :
    (RibbonWord.capNeg V).RealizesTangle (Quotient.mk _ (coloredCapNeg V)) :=
  ⟨_, capNegProjection V, capNegSlicing V, rfl, capNegSlicing_readWord V false⟩

end

end Turaev94.RibbonGraphs.QuadraticBend
