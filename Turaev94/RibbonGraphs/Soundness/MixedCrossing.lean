/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Elementary
public import Turaev94.RibbonGraphs.Soundness.GeometricModels
public import Turaev94.RibbonGraphs.Soundness.SingleEvent
import Turaev94.RibbonGraphs.RealizationProofs.InverseStacks

/-!
# The two orders of mixed crossing cancellation

The standard mixed crossing has a geometric inverse for either sign and any
two signed colors. Composing with this inverse characterizes both equations
of I.(3.2.g) by evaluation of the single upward-downward crossing slice.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonGraphs RibbonWord SignedColor

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Evaluate in the specified geometric category, with its prescribed composition and tensor. -/
noncomputable abbrev RibbonGraphCategoryData.evalInGeom (M : RibbonGraphCategoryData C)
    {s t : List (SignedColor C)} (w : RibbonWord s t) :=
  @RibbonWord.evalInGeom C _ _ _ (RibbonGraphCat C) M.category M.monoidal
    (fun s ↦ s) M.same M.append _ _ w

namespace RibbonGraphs.Crossing

/-- A crossing of either orientation at its standard depth in the specified category. -/
noncomputable def arrow (M : RibbonGraphCategoryData C) (sign : CrossingSign)
    (a b : SignedColor C) :=
  cast (M.same [a,b] [b,a]).symm
    (crossingTangle (signedDepth sign) (signedDepth_ne_zero sign) a b).val.isotopyClass

/-- Reversing the crossing depth cancels the crossing, for all four strand orientations. -/
theorem arrow_comp_reverse (M : RibbonGraphCategoryData C) (sign : CrossingSign)
    (a b : SignedColor C) :
    letI := M.category
    arrow M sign a b ≫ arrow M sign.reverse b a = 𝟙 (show RibbonGraphCat C from [a,b]) := by
  let := M.category
  let d := signedDepth sign
  have hd : d ≠ 0 := signedDepth_ne_zero sign
  have hr : signedDepth sign.reverse = -d := by cases sign <;> norm_num [d,signedDepth,CrossingSign.reverse]
  unfold arrow
  simp only [hr]
  exact (((M.stack _ _).2 _ ⟨inverseStack_stacked d hd a b⟩).symm.trans
    (congrArg (cast (M.same _ _).symm) (inverseStack_isotopyClass d a b))).trans (M.vertical _)

private theorem reverse_reverse (i : CrossingSign) : i.reverse.reverse = i := by cases i <;> rfl

private theorem inverse_iff {R : Type*} [Category* R] {a b : R} (f : a ⟶ b) (g y : b ⟶ a)
    (fg : f ≫ g = 𝟙 a) (gf : g ≫ f = 𝟙 b) :
    (f ≫ y = 𝟙 a ↔ y = g) ∧ (y ≫ f = 𝟙 b ↔ y = g) := by
  constructor
  · constructor
    · intro h
      calc
        y = (g ≫ f) ≫ y := by rw [gf, Category.id_comp]
        _ = g := by rw [Category.assoc, h, Category.comp_id]
    · rintro rfl
      exact fg
  · constructor
    · intro h
      calc
        y = y ≫ (f ≫ g) := by rw [fg, Category.comp_id]
        _ = g := by rw [← Category.assoc, h, Category.id_comp]
    · rintro rfl
      exact gf

/-- The two cancellation orders give equivalent tests of the value of the expanded Y crossing. -/
theorem mixed_cancel_iff (M : RibbonGraphCategoryData C) (i : CrossingSign) (V W : C) :
    let Z := zCross i V W
    let Y := y i.reverse W V
    let B := arrow M i (up W) (down V)
    (M.evalInGeom (Z.comp Y) = M.evalInGeom (.id [down V,up W]) ↔ M.evalInGeom Y = B) ∧
    (M.evalInGeom (Y.comp Z) = M.evalInGeom (.id [up W,down V]) ↔ M.evalInGeom Y = B) := by
  let := M.category
  let Z := zCross i V W
  let Y := y i.reverse W V
  let A := arrow M i.reverse (down V) (up W)
  let B := arrow M i (up W) (down V)
  have hz : M.evalInGeom Z = A := by cases i <;> rfl
  have hAB : A ≫ B = 𝟙 (show RibbonGraphCat C from [down V,up W]) := by
    simpa only [A,B,reverse_reverse] using arrow_comp_reverse M i.reverse (down V) (up W)
  have hBA : B ≫ A = 𝟙 (show RibbonGraphCat C from [up W,down V]) :=
    arrow_comp_reverse M i (up W) (down V)
  change (M.evalInGeom Z ≫ M.evalInGeom Y = 𝟙 _ ↔ M.evalInGeom Y = B) ∧
    (M.evalInGeom Y ≫ M.evalInGeom Z = 𝟙 _ ↔ M.evalInGeom Y = B)
  rw [hz]
  exact @inverse_iff (RibbonGraphCat C) M.category _ _ A B (M.evalInGeom Y) hAB hBA

/-- The sliced inverse crossing reads the expanded Y expression, using just the unit laws. -/
theorem evalInGeom_slicing_mixed (M : RibbonGraphCategoryData C) (i : CrossingSign) (V W : C) :
    M.evalInGeom (slicing (signedDepth i) (signedDepth_ne_zero i) (up W) (down V)).readWord =
      M.evalInGeom (y i.reverse W V) := by
  have h := @evalInGeom_readWord C _ _ _ (RibbonGraphCat C) M.category M.monoidal
    (fun s ↦ s) M.same M.append M.unit (fun x ↦ (M.unitors x).1) (fun x ↦ (M.unitors x).2)
    (signedDepth i) (signedDepth_ne_zero i) (up W) (down V) _ (slicing _ _ _ _)
  rw [signOfDepth_signedDepth] at h
  cases i <;> exact h

end RibbonGraphs.Crossing

end Turaev94
