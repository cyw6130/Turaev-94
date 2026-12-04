/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.WordCategory
import Turaev94.RibbonGraphs.ProjectionProofs.LocalMoves

/-!
# Bending both strands of a crossing

In the category of words the upward crossing is the right adjoint mate of
the downward crossing. Taking mates reverses composites, so the two downward
cancellation relations also cancel both orders of upward crossings (I.4.4).
-/

@[expose] public section

namespace Turaev94.WordBoundary

open CategoryTheory MonoidalCategory ExactPairing RibbonWord SignedColor

section
variable {M : Type*} [Category* M] [MonoidalCategory M]

/-- Bend the right input and left output of a two-strand word across an exact pairing. -/
def bendCrossing (X D U : M) [ExactPairing X D] (f : U ⊗ X ⟶ X ⊗ U) :
    D ⊗ U ⟶ U ⊗ D :=
  (ρ_ _).inv ≫ (D ⊗ U) ◁ η_ X D ≫
    (α_ (D ⊗ U) X D).inv ≫ (α_ D U X).hom ▷ D ≫ (D ◁ f) ▷ D ≫
    (α_ D X U).inv ▷ D ≫ (α_ (D ⊗ X) U D).hom ≫ ε_ X D ▷ (U ⊗ D) ≫ (λ_ _).hom

attribute [local instance] hasRightDualTensor

private theorem bend_bend (X Y : M) [HasRightDual X] [HasRightDual Y]
    (f : X ⊗ Y ⟶ Y ⊗ X) :
    bendCrossing X Xᘁ Yᘁ (bendCrossing Y Yᘁ X f) = rightAdjointMate f := by
  have coev : η_ (X ⊗ Y) ((X ⊗ Y)ᘁ) =
      η_ X Xᘁ ⊗≫ (X ◁ η_ Y Yᘁ) ▷ Xᘁ ⊗≫ 𝟙 ((X ⊗ Y) ⊗ (Yᘁ ⊗ Xᘁ)) := rfl
  have ev : ε_ (Y ⊗ X) ((Y ⊗ X)ᘁ) =
      𝟙 ((Xᘁ ⊗ Yᘁ) ⊗ (Y ⊗ X)) ⊗≫ Xᘁ ◁ (ε_ Y Yᘁ ▷ X) ⊗≫ ε_ X Xᘁ := rfl
  unfold bendCrossing rightAdjointMate
  rw [coev, ev]
  monoidal

end

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] {mode : Bool}

theorem ofWord_bend (u : SignedColor C) (V : C)
    (f : RibbonWord [u,down V] [down V,u]) :
    ofWord mode (((RibbonWord.id [up V,u]).tensor (cup V)).comp
      ((((RibbonWord.id [up V]).tensor f).tensor (.id [up V])).comp
        ((cap V).tensor (.id [u,up V])))) =
      bendCrossing (strand mode (down V)) (strand mode (up V)) (strand mode u) (ofWord mode f) := by
  let U := strand mode u
  let D := strand mode (up V)
  let X := strand mode (down V)
  let A := (D ⊗ U) ◁ η_ X D
  let B := (D ◁ ofWord mode f) ▷ D
  let E := ε_ X D ▷ (U ⊗ D)
  change A ≫ B ≫ E = 𝟙 _ ≫ A ≫ 𝟙 _ ≫ (𝟙 (D ⊗ U ⊗ X) ▷ D) ≫ B ≫ (𝟙 (D ⊗ X ⊗ U) ▷ D) ≫ 𝟙 _ ≫ E ≫ 𝟙 _
  simp only [id_whiskerRight, Category.id_comp]
  repeat' first | erw [Category.id_comp] | erw [Category.comp_id]
  rfl

attribute [local instance] hasRightDualTensor

theorem ofWord_t (σ : CrossingSign) (V W : C) :
    ofWord mode (t σ V W) =
      rightAdjointMate (X := strand mode (down V) ⊗ strand mode (down W))
        (Y := strand mode (down W) ⊗ strand mode (down V)) (ofWord mode (xCross σ V W)) := by
  exact (ofWord_bend (up W) V (y σ W V)).trans
    ((congrArg (bendCrossing (strand mode (down V)) (strand mode (up V)) (strand mode (up W))) (ofWord_bend (mode := mode) (down V) W (xCross σ V W))).trans
      (bend_bend (strand mode (down V)) (strand mode (down W)) _))

/-- Reidemeister II with both strands upward, for either choice of the first overpass. -/
theorem _root_.Turaev94.WordEquiv.crossing_up_up_cancel (σ : CrossingSign) (V W : C) :
    WordEquiv mode ((crossing σ (up V) (up W)).comp (crossing σ.reverse (up W) (up V)))
      (RibbonWord.id [up V,up W]) := by
  apply (ofWord_eq_iff ..).mp
  change ofWord mode (t σ V W) ≫ ofWord mode (t σ.reverse W V) = _
  let X := strand mode (down V) ⊗ strand mode (down W)
  let Y := strand mode (down W) ⊗ strand mode (down V)
  let f : X ⟶ Y := ofWord mode (xCross σ V W)
  let g : Y ⟶ X := ofWord mode (xCross σ.reverse W V)
  have h : g ≫ f = 𝟙 Y := by
    cases σ <;> exact (ofWord_eq_iff ..).mpr (WordEquiv.crossing_down_down_cancel _ W V)
  rw [ofWord_t, ofWord_t]
  exact (comp_rightAdjointMate (f := g) (g := f)).symm.trans
    ((congrArg rightAdjointMate h).trans rightAdjointMate_id)

end Turaev94.WordBoundary
