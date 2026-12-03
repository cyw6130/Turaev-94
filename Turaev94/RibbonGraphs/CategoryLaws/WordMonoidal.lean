/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Strict monoidal coherence for concatenated boundary words

Horizontal composition on arrows determines a monoidal structure once it
preserves identities and composition and respects word unit and associativity.
The structural isomorphisms transport along the corresponding list equalities.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

variable {α : Type*} [Category* (List α)]

theorem word_naturality_of_heq {r s t u : List α} (p : r = t) (q : s = u)
    (f : r ⟶ s) (g : t ⟶ u) (h : HEq f g) : f ≫ eqToHom q = eqToHom p ≫ g := by
  cases p
  cases q
  simpa only [eqToHom_refl,Category.id_comp,Category.comp_id] using eq_of_heq h

/-- The tensor on arrows of a category on words extends to strict monoidal structure. -/
@[instance_reducible] def monoidalCategoryOfAppend
    (tensor : ∀ {r s t u : List α}, (r ⟶ s) → (t ⟶ u) → (r++t ⟶ s++u))
    (identities : ∀ r s, tensor (𝟙 r) (𝟙 s) = 𝟙 (r++s))
    (interchange : ∀ {r s t u v w : List α} (g : r ⟶ s) (h : t ⟶ u) (i : s ⟶ v) (j : u ⟶ w),
      tensor g h ≫ tensor i j = tensor (g ≫ i) (h ≫ j))
    (assoc : ∀ {r s t u v w : List α} (g : r ⟶ s) (h : t ⟶ u) (i : v ⟶ w),
      HEq (tensor (tensor g h) i) (tensor g (tensor h i)))
    (left : ∀ {r s : List α} (g : r ⟶ s), HEq (tensor (𝟙 []) g) g)
    (right : ∀ {r s : List α} (g : r ⟶ s), HEq (tensor g (𝟙 [])) g) :
    MonoidalCategory (List α) := by
  letI st : MonoidalCategoryStruct (List α) := {
    tensorUnit := [], tensorObj := List.append
    whiskerLeft := fun x {_ _} f ↦ tensor (𝟙 x) f
    whiskerRight := fun {_ _} f y ↦ tensor f (𝟙 y)
    tensorHom := @tensor
    associator := fun x y z ↦ eqToIso (List.append_assoc x y z)
    leftUnitor := fun x ↦ eqToIso (List.nil_append x)
    rightUnitor := fun x ↦ eqToIso (List.append_nil x) }
  have transports {a b c d : List α} (h : a = b) (k : c = d) :
      tensor (eqToHom h) (eqToHom k) = eqToHom (congrArg₂ List.append h k) := by
    cases h; cases k
    exact identities _ _
  refine MonoidalCategory.ofTensorHom identities (by intros; rfl) (by intros; rfl) (fun {_ _ _ _ _ _} f h g j ↦ interchange f h g j)
    (fun {_ _ _ _ _ _} g h i ↦ word_naturality_of_heq (List.append_assoc ..) (List.append_assoc ..) _ _ (assoc g h i))
    (fun {_ _} g ↦ word_naturality_of_heq (List.nil_append _) (List.nil_append _) _ _ (left g))
    (fun {_ _} g ↦ word_naturality_of_heq (List.append_nil _) (List.append_nil _) _ _ (right g)) ?_ ?_
  · intro w x y z
    change tensor (eqToHom (List.append_assoc w x y)) (eqToHom (rfl : z=z)) ≫ eqToHom (List.append_assoc w (x++y) z) ≫
      tensor (eqToHom (rfl : w=w)) (eqToHom (List.append_assoc x y z)) = eqToHom (List.append_assoc (w++x) y z) ≫ eqToHom (List.append_assoc w x (y++z))
    simp only [transports,eqToHom_trans]
  · intro x y
    change eqToHom (List.append_assoc x [] y) ≫ tensor (eqToHom (rfl : x=x)) (eqToHom (List.nil_append y)) =
      tensor (eqToHom (List.append_nil x)) (eqToHom (rfl : y=y))
    simp only [transports,eqToHom_trans]

end Turaev94.RibbonGraphs

