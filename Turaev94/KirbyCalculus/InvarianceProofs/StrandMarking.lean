/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ReorientedDrawing
public import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Recording the piece number at every cut of a closed ribbon graph

Give each band and annulus a distinct color in a codiscrete category. The
unique coupon morphism accepts every ordered list of incident bands. A
complete slicing with these colors retains the identity and direction of
each strand through consecutive regular cuts.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection

/-- Colors for tracking pieces. The extra object supplies the unit even on the empty graph. -/
abbrev StrandMark (A : Type*) := Codiscrete (Option A)

namespace StrandMark

scoped instance (A : Type*) : MonoidalCategory (StrandMark A) where
  tensorObj _ _ := ⟨none⟩
  whiskerLeft _ {_ _} _ := ()
  whiskerRight {_ _} _ _ := ()
  tensorUnit := ⟨none⟩
  associator _ _ _ := Codiscrete.iso _ _
  leftUnitor _ := Codiscrete.iso _ _
  rightUnitor _ := Codiscrete.iso _ _

scoped instance (A : Type*) : RightRigidCategory (StrandMark A) where
  rightDual x := { rightDual := x, exact := { coevaluation' := (), evaluation' := () } }

end StrandMark

open scoped StrandMark

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (G : ColoredRibbonSurface C [] [])

/-- A marked copy of a closed drawing with the same geometric pieces. -/
abbrev markedSurface : ColoredRibbonSurface (StrandMark G.surface.Strand) [] [] where
  surface := G.surface
  bandColor b := ⟨some (.inl b)⟩
  annulusColor a := ⟨some (.inr a)⟩
  input_colors i := i.elim0
  output_colors i := i.elim0
  couponColor _ := ()

/-- Marking pieces preserves all the geometric conditions on the projection. -/
def markedDrawing (D : StandardProjection G) : StandardProjection (markedSurface G) where
  frame := D.frame
  flat := D.flat
  disjoint_frames := D.disjoint_frames
  band_blackboard := D.band_blackboard
  annulus_blackboard := D.annulus_blackboard
  coupon_blackboard := D.coupon_blackboard
  regular := D.regular
  separated_depth := D.separated_depth
  double_points := D.double_points
  transverse := D.transverse
  interior_crossings := D.interior_crossings
  coupon_contacts := D.coupon_contacts

/-- The same event viewed in the marked drawing. -/
def markEvent : Event G ≃ Event (markedSurface G) where
  toFun
    | .crossing p q => .crossing p q
    | .minimum p => .minimum p
    | .maximum p => .maximum p
    | .coupon q => .coupon q
  invFun
    | .crossing p q => .crossing p q
    | .minimum p => .minimum p
    | .maximum p => .maximum p
    | .coupon q => .coupon q
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

theorem occurs_markEvent (e : Event G) : (markEvent G e).Occurs ↔ e.Occurs := by cases e <;> rfl

theorem lower_markEvent (D : StandardProjection G) (e : Event G) :
    (markEvent G e).lower (markedDrawing G D) = e.lower D := by cases e <;> rfl

theorem upper_markEvent (D : StandardProjection G) (e : Event G) :
    (markEvent G e).upper (markedDrawing G D) = e.upper D := by cases e <;> rfl

/-- A generic projected graph remains generic when colored by its component numbers. -/
theorem isGeneric_markedDrawing {D : StandardProjection G} (h : D.IsGeneric) :
    (markedDrawing G D).IsGeneric where
  finite := by
    convert h.finite.image (markEvent G) using 1
    ext f
    obtain ⟨e,rfl⟩ := (markEvent G).surjective f
    rw [(markEvent G).injective.mem_set_image]
    exact occurs_markEvent G e
  isolated e f he hf ne := by
    obtain ⟨e,rfl⟩ := (markEvent G).surjective e
    obtain ⟨f,rfl⟩ := (markEvent G).surjective f
    simp only [upper_markEvent, lower_markEvent]
    exact h.isolated e f ((occurs_markEvent G e).mp he) ((occurs_markEvent G f).mp hf)
      (fun h ↦ ne (congrArg _ h))
  critical_extremum := h.critical_extremum
  min_nondegenerate := h.min_nondegenerate
  max_nondegenerate := h.max_nondegenerate

end Turaev94.KirbyCalculus
