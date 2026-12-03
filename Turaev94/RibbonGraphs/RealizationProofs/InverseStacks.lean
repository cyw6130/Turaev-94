/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.DrawnStack
public import Turaev94.RibbonGraphs.RealizationProofs.InverseRelations

/-!
# Explicit stacked representatives of cancelling twists and crossings

These representatives are the images of the vertical diagram under the constructed
ambient isotopies. The formulas are stationary in collars of width one eighth, and
through-band matching verifies every field of the geometric stack.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

namespace Twist

theorem cancellationIsotopy_collared (n : ℤ) : (cancellationIsotopy n).Collared := by
  refine ⟨1/8,by norm_num,fun p hp ↦ ?_⟩
  rw [cancellationIsotopy,rotationIsotopy_endpoint]
  have he : cancellingAngle n p.2.2 = 0 := by
    rcases hp with h|h
    · rw [cancellingAngle_lower n (by linarith),angle,crossingTime_bottom (by linarith),mul_zero]
    · rw [cancellingAngle_upper n (by linarith),angle,crossingTime_top (by linarith)]
      push_cast
      ring
  rw [he,rotate_zero]

/-- An explicit coupon-free stack of the two helicoidal charts. -/
def inverseStack (n : ℤ) (a : SignedColor C) : ColoredRibbonTangle C [a] [a] :=
  (cancellationIsotopy n).drawnTangle (cancellationIsotopy_collared n) [a]

def inverseStack_stacked (n : ℤ) (a : SignedColor C) :
    StackedRepresentative (coloredTangle n a).val (coloredTangle (-n) a).val (inverseStack n a).val := by
  apply ThroughBands.stackedDrawn (G := (coloredTangle n a).val) (H := (coloredTangle (-n) a).val)
    (throughBands n a) (cancellationIsotopy n) (cancellationIsotopy_collared n) rfl rfl rfl rfl
  · intro i
    change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨rfl,rfl⟩
  · intro i
    change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨rfl,rfl⟩
  · intro i p hp
    change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact cancellationIsotopy_lower n p.1 p.2 hp.2.2
  · intro i p hp
    change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact cancellationIsotopy_upper n p.1 p.2 hp.2.1

theorem inverseStack_isotopyClass (n : ℤ) (a : SignedColor C) :
    (inverseStack n a).val.isotopyClass = (verticalTangle [a]).val.isotopyClass :=
  (((verticalTangle [a]).val.isotopyClass_eq_iff _).mpr ((cancellationIsotopy n).ambientIsotopic_drawnTangle
    (cancellationIsotopy_collared n) [a])).symm

end Twist

namespace Crossing

theorem inversePairIsotopy_collared (d : ℝ) : (inversePairIsotopy d).Collared := by
  refine ⟨1/8,by norm_num,fun p hp ↦ ?_⟩
  change draw d 1 p = p
  rcases hp with h|h
  · simp [draw,excursion,depthOffset,crossingTime_bottom (show 2*p.2.2 ≤ 1/4 by linarith),
      crossingTime_bottom (show 2*p.2.2-1 ≤ 1/4 by linarith),motion_zero]
  · simp [draw,excursion,depthOffset,crossingTime_top (show 3/4 ≤ 2*p.2.2 by linarith),
      crossingTime_top (show 3/4 ≤ 2*p.2.2-1 by linarith),motion_zero]

/-- An explicit coupon-free stack of the two oppositely signed crossings. -/
def inverseStack (d : ℝ) (a b : SignedColor C) : ColoredRibbonTangle C [a,b] [a,b] :=
  (inversePairIsotopy d).drawnTangle (inversePairIsotopy_collared d) [a,b]

def inverseStack_stacked (d : ℝ) (hd : d ≠ 0) (a b : SignedColor C) :
    StackedRepresentative (crossingTangle d hd a b).val
      (crossingTangle (-d) (neg_ne_zero.mpr hd) b a).val (inverseStack d a b).val := by
  apply ThroughBands.stackedDrawn (G := (crossingTangle d hd a b).val)
    (H := (crossingTangle (-d) _ b a).val) (throughBands d hd a b)
    (inversePairIsotopy d) (inversePairIsotopy_collared d) rfl rfl rfl rfl
  · intro i
    change Fin 2 at i
    fin_cases i <;> exact ⟨rfl,rfl⟩
  · intro i
    change Fin 2 at i
    fin_cases i <;> exact ⟨rfl,rfl⟩
  · intro i p hp
    exact inversePairIsotopy_lower d hd i hp.1 hp.2.2
  · intro i p hp
    exact inversePairIsotopy_upper d hd i hp.1 hp.2.1

theorem inverseStack_isotopyClass (d : ℝ) (a b : SignedColor C) :
    (inverseStack d a b).val.isotopyClass = (verticalTangle [a,b]).val.isotopyClass :=
  (((verticalTangle [a,b]).val.isotopyClass_eq_iff _).mpr ((inversePairIsotopy d).ambientIsotopic_drawnTangle
    (inversePairIsotopy_collared d) [a,b])).symm

end Crossing

end

end Turaev94.RibbonGraphs
