/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.BendSlicing
public import Turaev94.RibbonGraphs.RealizationProofs.Tangle

/-!
# Realization of coevaluation and evaluation

On the positive cup the core points to the right at its minimum. After the half-turn
forming the positive cap its band direction is reversed, so the directed core again
points right at the maximum. Thus the two readings are the positive generating bends.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.QuadraticBend

open CategoryTheory Set StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

theorem cup_chart (V : C) (i : Fin (coloredCup V).val.surface.bands) :
    ((coloredCup V).val.surface.band i).param = point 1 1 := rfl

theorem cap_chart (V : C) (i : Fin (coloredCap V).val.surface.bands) :
    ((coloredCap V).val.surface.band i).param = point (-1) 0 := rfl

def cupProjection (V : C) : StandardProjection (coloredCup V).val :=
  projection (cup_chart V) one_ne_zero rfl rfl

def capProjection (V : C) : StandardProjection (coloredCap V).val :=
  projection (cap_chart V) (neg_ne_zero.mpr one_ne_zero) rfl rfl

theorem cup_feature_read (V : C) :
    (feature (cup_chart V) one_ne_zero (0 : Fin 1)).read = ⟨_, _, RibbonWord.cup V⟩ := by
  unfold feature
  erw [dite_eq_left (zero_lt_one : (0:ℝ) < 1)]
  dsimp only [LocalFeature.read]
  have ht := tangent_eq (cup_chart V) (0 : Fin 1) (⟨1/2, by norm_num⟩)
  have hv := congrArg Prod.fst ht
  change ((coloredCup V).val.surface.tangent (center (0 : Fin 1))).1 =
    1*(1/2)*deriv horizontal (1/2) at hv
  have hd : (coloredCup V).val.surface.direction (.inl (0 : Fin 1)) = 1 := rfl
  have hp : 0 < (coloredCup V).val.surface.direction (.inl (0 : Fin 1)) *
      ((coloredCup V).val.surface.tangent (center (0 : Fin 1))).1 := by
    rw [hd,hv,hasDerivAt_horizontal_half.deriv]
    norm_num
  erw [ite_eq_left hp]
  rfl

theorem cap_feature_read (V : C) :
    (feature (cap_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1)).read =
      ⟨_, _, RibbonWord.cap V⟩ := by
  unfold feature
  erw [dite_eq_right (by norm_num : ¬0 < (-1:ℝ))]
  dsimp only [LocalFeature.read]
  have ht := tangent_eq (cap_chart V) (0 : Fin 1) (⟨1/2, by norm_num⟩)
  have hv := congrArg Prod.fst ht
  change ((coloredCap V).val.surface.tangent (center (0 : Fin 1))).1 =
    (-1)*(1/2)*deriv horizontal (1/2) at hv
  have hd : (coloredCap V).val.surface.direction (.inl (0 : Fin 1)) = -1 := rfl
  have hp : 0 < (coloredCap V).val.surface.direction (.inl (0 : Fin 1)) *
      ((coloredCap V).val.surface.tangent (center (0 : Fin 1))).1 := by
    rw [hd,hv,hasDerivAt_horizontal_half.deriv]
    norm_num
  erw [ite_eq_left hp]
  rfl

/-- The unique slice through the minimum of the positive cup. -/
def cupSlicing (V : C) : SlicedProjection (cupProjection V) :=
  .ofSingleRead (projection_isGeneric (cup_chart V) one_ne_zero (0 : Fin 1) rfl rfl rfl)
    _ (feature_context (cup_chart V) one_ne_zero (0 : Fin 1) rfl)
    (event_eq_extremum (cup_chart V) one_ne_zero (0 : Fin 1) rfl rfl rfl) _ (cup_feature_read V)

/-- The unique slice through the maximum of the positive cap. -/
def capSlicing (V : C) : SlicedProjection (capProjection V) :=
  .ofSingleRead (projection_isGeneric (cap_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1) rfl rfl rfl)
    _ (feature_context (cap_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1) rfl)
    (event_eq_extremum (cap_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1) rfl rfl rfl)
    _ (cap_feature_read V)

theorem cupSlicing_readWord (V : C) (mode : Bool) :
    WordEquiv mode (cupSlicing V).readWord (RibbonWord.cup V) :=
  SlicedProjection.ofSingleRead_readWord mode _ _ _ _ _ _

theorem capSlicing_readWord (V : C) (mode : Bool) :
    WordEquiv mode (capSlicing V).readWord (RibbonWord.cap V) :=
  SlicedProjection.ofSingleRead_readWord mode _ _ _ _ _ _

theorem realizesTangle_cup (V : C) :
    (RibbonWord.cup V).RealizesTangle (Quotient.mk _ (coloredCup V)) :=
  ⟨_, cupProjection V, cupSlicing V, rfl, cupSlicing_readWord V false⟩

theorem realizesTangle_cap (V : C) :
    (RibbonWord.cap V).RealizesTangle (Quotient.mk _ (coloredCap V)) :=
  ⟨_, capProjection V, capSlicing V, rfl, capSlicing_readWord V false⟩

end

end Turaev94.RibbonGraphs.QuadraticBend
