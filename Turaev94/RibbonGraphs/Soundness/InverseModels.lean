/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeometricEvaluation
import Turaev94.RibbonGraphs.RealizationProofs.InverseStacks

/-!
# Cancellation on the geometric crossing and twist generators

The vertical identity and composition specifications of I.2.3 turn the
isotopies of the explicit cancelling stacks into identities of morphisms.
Both orders of the two generators are included.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory MonoidalCategory RibbonGraphs SignedColor

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R : Type*} [Category.{max u v} R] [MonoidalCategory R]
  (obj : List (SignedColor C) → R)
  (same : ∀ s t, (obj s ⟶ obj t) = RibbonGraphHom C s t)
  (append : ∀ s t, obj s ⊗ obj t = obj (s ++ t))
  (vertical : ∀ s, cast (same s s).symm (verticalTangle s).val.isotopyClass = 𝟙 (obj s))
  (stack : ∀ {r s t} (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)
    (K : ColoredRibbonSurface C r t), Nonempty (StackedRepresentative G H K) →
      cast (same r t).symm K.isotopyClass =
        cast (same r s).symm G.isotopyClass ≫ cast (same s t).symm H.isotopyClass)

include vertical stack in
private theorem evalInGeom_comp_eq_id_of_vertical_stack {s t} (f : RibbonGenerator s t)
    (g : RibbonGenerator t s) (K : ColoredRibbonSurface C s s)
    (hstack : StackedRepresentative f.geometricRepresentative g.geometricRepresentative K)
    (hK : K.isotopyClass = (verticalTangle s).val.isotopyClass) :
    evalInGeom obj same append ((ofGenerator f).comp (ofGenerator g)) =
      evalInGeom obj same append (id s) := by
  rw [evalInGeom_comp, evalInGeom_ofGenerator, evalInGeom_ofGenerator, evalInGeom_id,
    ← stack _ _ K ⟨hstack⟩, hK, vertical]

include vertical stack in
/-- Both signs of the Reidemeister II cancellation I.(3.2.d). -/
theorem evalInGeom_crossing_cancel (sign : CrossingSign) (V W : C) :
    evalInGeom obj same append ((xCross sign V W).comp (xCross sign.reverse W V)) =
      evalInGeom obj same append (id [down V, down W]) := by
  let a := down V
  let b := down W
  cases sign with
  | pos =>
    exact evalInGeom_comp_eq_id_of_vertical_stack obj same append vertical stack _ _ _
      (Crossing.inverseStack_stacked 1 one_ne_zero a b) (Crossing.inverseStack_isotopyClass 1 a b)
  | neg =>
    have h := Crossing.inverseStack_stacked (-1) (neg_ne_zero.mpr one_ne_zero) a b
    simp only [neg_neg] at h
    exact evalInGeom_comp_eq_id_of_vertical_stack obj same append vertical stack _ _ _ h
      (Crossing.inverseStack_isotopyClass (-1) a b)

include vertical stack in
/-- Both signs of the inverse full-twist relation I.(3.2.e). -/
theorem evalInGeom_twist_cancel (sign : CrossingSign) (V : C) :
    evalInGeom obj same append ((twist sign V).comp (twist sign.reverse V)) =
      evalInGeom obj same append (id [down V]) := by
  cases sign with
  | pos =>
    exact evalInGeom_comp_eq_id_of_vertical_stack obj same append vertical stack _ _ _
      (Twist.inverseStack_stacked 1 (down V)) (Twist.inverseStack_isotopyClass 1 (down V))
  | neg =>
    have h := Twist.inverseStack_stacked (-1) (down V)
    rw [neg_neg] at h
    exact evalInGeom_comp_eq_id_of_vertical_stack obj same append vertical stack _ _ _ h
      (Twist.inverseStack_isotopyClass (-1) (down V))

end Turaev94.RibbonWord
