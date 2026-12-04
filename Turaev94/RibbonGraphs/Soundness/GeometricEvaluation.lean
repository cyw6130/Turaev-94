/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Generators
public import Mathlib.Combinatorics.Quiver.Cast

/-!
# Evaluation on geometric ribbon generators

For a category structure as in I.2.3, a generator evaluates to the class of
its embedded representative. Tensor products require transport from the
tensor of the two boundary objects to their appended list. Composition has
the same intermediate object on both sides.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory MonoidalCategory RibbonGraphs

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R : Type*} [Category.{max u v} R] [MonoidalCategory R]
  (obj : List (SignedColor C) → R)
  (same : ∀ s t, (obj s ⟶ obj t) = RibbonGraphHom C s t)
  (append : ∀ s t, obj s ⊗ obj t = obj (s ++ t))

/-- Interpret a ribbon word in the geometric category on signed boundary lists. -/
noncomputable def evalInGeom {s t : List (SignedColor C)} : RibbonWord s t → (obj s ⟶ obj t)
  | .id s => 𝟙 (obj s)
  | .ofGenerator f => cast (same _ _).symm f.geometricRepresentative.isotopyClass
  | .comp f g => evalInGeom f ≫ evalInGeom g
  | .tensor f g => Quiver.Hom.cast (append _ _) (append _ _)
      (evalInGeom f ⊗ₘ evalInGeom g)

variable {a b c d s t : List (SignedColor C)}

@[simp] theorem evalInGeom_id (s : List (SignedColor C)) :
    evalInGeom obj same append (.id s) = 𝟙 (obj s) := rfl

theorem evalInGeom_ofGenerator (g : RibbonGenerator s t) :
    evalInGeom obj same append (.ofGenerator g) =
      cast (same s t).symm g.geometricRepresentative.isotopyClass := rfl

@[simp] theorem evalInGeom_comp (f : RibbonWord a b) (g : RibbonWord b c) :
    evalInGeom obj same append (f.comp g) = evalInGeom obj same append f ≫ evalInGeom obj same append g := rfl

theorem evalInGeom_tensor (f : RibbonWord a b) (g : RibbonWord c d) :
    evalInGeom obj same append (f.tensor g) =
      Quiver.Hom.cast (append a c) (append b d)
        (evalInGeom obj same append f ⊗ₘ evalInGeom obj same append g) := rfl

theorem evalInGeom_tensor_heq (f : RibbonWord a b) (g : RibbonWord c d) :
    HEq (evalInGeom obj same append (f.tensor g))
      (evalInGeom obj same append f ⊗ₘ evalInGeom obj same append g) :=
  Quiver.Hom.cast_heq ..

theorem evalInGeom_castBoundary_heq {a' b' : List (SignedColor C)}
    (ha : a = a') (hb : b = b') (f : RibbonWord a b) :
    HEq (evalInGeom obj same append (f.castBoundary ha hb)) (evalInGeom obj same append f) := by
  subst a' b'
  rfl

private theorem id_heq_of_eq {R : Type*} [Category* R] {a b : R} (h : a = b) :
    HEq (𝟙 a) (𝟙 b) := by cases h; rfl

theorem evalInGeom_tensor_id (a b : List (SignedColor C)) :
    evalInGeom obj same append ((id a).tensor (id b)) = evalInGeom obj same append (id (a ++ b)) := by
  apply eq_of_heq
  refine (evalInGeom_tensor_heq obj same append _ _).trans ?_
  rw [evalInGeom_id, evalInGeom_id, id_tensorHom_id, evalInGeom_id]
  exact id_heq_of_eq (append a b)

theorem evalInGeom_interchange (f : RibbonWord a b) (g : RibbonWord b c)
    (h : RibbonWord d s) (k : RibbonWord s t) :
    evalInGeom obj same append ((f.comp g).tensor (h.comp k)) =
      evalInGeom obj same append ((f.tensor h).comp (g.tensor k)) := by
  apply eq_of_heq
  refine (evalInGeom_tensor_heq obj same append _ _).trans ?_
  rw [evalInGeom_comp, evalInGeom_comp, ← tensorHom_comp_tensorHom, evalInGeom_comp]
  exact heq_comp (append a d) (append b s) (append c t)
    (evalInGeom_tensor_heq obj same append _ _).symm (evalInGeom_tensor_heq obj same append _ _).symm

end Turaev94.RibbonWord
