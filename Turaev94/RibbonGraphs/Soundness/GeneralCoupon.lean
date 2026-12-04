/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.MixedCrossing
public import Turaev94.RibbonGraphs.Completeness.CouponBelt

/-!
# Geometric block crossings at arbitrary coupon boundaries

The traversing strand in Figure I.3.1 points down, so at each step its
crossing is a single X or Z generator. Its inverse uses the oppositely
directed geometric crossing. These give invertible arrows on every ordered
input and output block, including lists with upward strands.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory RibbonWord SignedColor

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace CouponSlide

private theorem reverse_reverse (i : CrossingSign) : i.reverse.reverse = i := by cases i <;> rfl

/-- The geometric arrow of a single directed crossing, for all four choices of orientations. -/
def crossingIso (M : RibbonGraphCategoryData C) (i : CrossingSign) (a b : SignedColor C) :
    letI := M.category
    (show RibbonGraphCat C from [a,b]) ≅ (show RibbonGraphCat C from [b,a]) := by
  let := M.category
  exact {
    hom := Crossing.arrow M i a b
    inv := Crossing.arrow M i.reverse b a
    hom_inv_id := Crossing.arrow_comp_reverse M i a b
    inv_hom_id := by simpa only [reverse_reverse] using Crossing.arrow_comp_reverse M i.reverse b a}

/-- Downward-over-block crossings have the prescribed single-crossing value at every slot. -/
theorem evalInGeom_crossing_down (M : RibbonGraphCategoryData C) (i : CrossingSign) (V : C)
    (b : SignedColor C) :
    letI := M.category
    M.evalInGeom (crossing i (down V) b) = (crossingIso M i (down V) b).hom := by
  cases i <;> cases b <;> rfl

private theorem cast_isIso {D : Type*} [Category* D] {a b c d : D} (h : a = c) (k : b = d)
    (f : a ⟶ b) [IsIso f] : IsIso (Quiver.Hom.cast h k f) := by subst c d; exact ‹IsIso f›

private theorem tensor_isIso (M : RibbonGraphCategoryData C) {a b c d : List (SignedColor C)}
    (f : RibbonWord a b) (g : RibbonWord c d) :
    letI := M.category
    IsIso (M.evalInGeom f) → IsIso (M.evalInGeom g) → IsIso (M.evalInGeom (f.tensor g)) := by
  let := M.category
  let := M.monoidal
  intro hf hg
  have h := @MonoidalCategory.tensor_isIso (RibbonGraphCat C) M.category M.monoidal a b c d
    (M.evalInGeom f) hf (M.evalInGeom g) hg
  exact @cast_isIso (RibbonGraphCat C) M.category _ _ _ _ (M.append a c) (M.append b d) _ h

theorem isIso_evalInGeom_crossRight (M : RibbonGraphCategoryData C) (i : CrossingSign) (V : C)
    (s : List (SignedColor C)) :
    letI := M.category
    IsIso (M.evalInGeom (crossRight i (down V) s)) := by
  let := M.category
  let := M.monoidal
  have identity (r : List (SignedColor C)) : IsIso (M.evalInGeom (.id r)) :=
    @IsIso.id (RibbonGraphCat C) M.category r
  induction s with
  | nil => exact identity _
  | cons b s ih =>
    have hc : IsIso (M.evalInGeom (crossing i (down V) b)) := by
      exact (evalInGeom_crossing_down M i V b).symm ▸ (crossingIso M i (down V) b).isIso_hom
    have lo := tensor_isIso M _ _ hc (identity s)
    have hi := tensor_isIso M _ _ (identity [b]) ih
    exact @IsIso.comp_isIso _ M.category _ _ _ _ _ lo hi

/-- Transport along the actual geometric arrows of Figure I.3.1. -/
def blockIso (M : RibbonGraphCategoryData C) (i : CrossingSign) (V : C) (s : List (SignedColor C)) :
    letI := M.category
    (show RibbonGraphCat C from down V :: s) ≅ (show RibbonGraphCat C from s ++ [down V]) :=
  @asIso (RibbonGraphCat C) M.category _ _ _ (isIso_evalInGeom_crossRight M i V s)

/-- The two coupon paths agree precisely when transporting the left tensor
of the label across the two geometric block isomorphisms gives its right tensor. -/
theorem evalInGeom_slide_iff (M : RibbonGraphCategoryData C) {s t : List (SignedColor C)}
    (f : boundaryObject s ⟶ boundaryObject t) (i : CrossingSign) (V : C) :
    letI := M.category
    let c := RibbonWord.ofGenerator (.coupon f)
    M.evalInGeom ((crossRight i (down V) s).comp (c.tensor (.id [down V]))) =
      M.evalInGeom (((RibbonWord.id [down V]).tensor c).comp (crossRight i (down V) t)) ↔
    M.evalInGeom (c.tensor (.id [down V])) =
      (blockIso M i V s).inv ≫ M.evalInGeom ((RibbonWord.id [down V]).tensor c) ≫ (blockIso M i V t).hom := by
  let := M.category
  exact (@Iso.eq_inv_comp (RibbonGraphCat C) M.category _ _ _ (blockIso M i V s) _ _).symm

end CouponSlide

namespace CouponBelt

/-- At a one-band boundary the recursive belt word evaluates to the single
strand twist, with the dual-mate expression on an upward strand. -/
theorem evalInGeom_fullTwist_singleton (M : RibbonGraphCategoryData C) (i : CrossingSign) (a : SignedColor C) :
    M.evalInGeom (fullTwist i [a]) = M.evalInGeom (strandTwist i a) := by
  let := M.category
  let := M.monoidal
  have unit := @evalInGeom_tensor_unit_right (RibbonGraphCat C) M.category M.monoidal C _ _ _
    (fun x ↦ x) M.same M.append _ _ M.unit (fun x ↦ (M.unitors x).2) (strandTwist i a)
  change M.evalInGeom ((strandTwist i a).tensor (.id [])) ≫ (𝟙 _ ≫ 𝟙 _) = _
  erw [@Category.id_comp (RibbonGraphCat C) M.category,@Category.comp_id (RibbonGraphCat C) M.category]
  exact unit

/-- The target of the belt move is represented by the actual rigidly rotated
coupon, including every lower and upper attachment interval. -/
theorem evalInGeom_coupon_eq_surface (M : RibbonGraphCategoryData C) {s t : List (SignedColor C)}
    (f : boundaryObject s ⟶ boundaryObject t) :
    M.evalInGeom (.ofGenerator (.coupon f)) = cast (M.same s t).symm (surface f (-1)).isotopyClass :=
  congrArg (cast (M.same s t).symm) (belt_isotopyClass_eq f).symm

end CouponBelt

end

end Turaev94.RibbonGraphs
