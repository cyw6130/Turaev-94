/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.DualBends
public import Turaev94.RibbonGraphs.WordEvalProofs.Elementary

/-!
# Changing the strand objects at an ordered cut

An isomorphism on each marked strand gives an isomorphism on the cut.
Splitting a cut commutes with that isomorphism, so vertical strands and
horizontal juxtaposition preserve a commuting square of local evaluations.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory TauCeti SignedColor

variable {M C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ordered tensor of the objects carried by a list of marks. -/
abbrev cutObject (f : M → SignedColor C) (s : List M) := boundaryObject (s.map f)

/-- The tensor product of the individual strand isomorphisms at a cut. -/
def cutIso {f g : M → SignedColor C} (e : ∀ i, (f i).object ≅ (g i).object) :
    (s : List M) → cutObject f s ≅ cutObject g s
  | [] => Iso.refl _
  | a :: l => tensorIso (e a) (cutIso e l)

/-- Split an interpreted cut at a specified mark, preserving the trailing unit. -/
def cutAppendIso (f : M → SignedColor C) : (s t : List M) →
    cutObject f (s ++ t) ≅ cutObject f s ⊗ cutObject f t
  | [], t => (λ_ (cutObject f t)).symm
  | a :: s, t => whiskerLeftIso (f a).object (cutAppendIso f s t) ≪≫ (α_ _ _ _).symm

/-- Splitting an ordered cut respects the individual changes of object. -/
theorem cutIso_append_hom {f g : M → SignedColor C} (e : ∀ i, (f i).object ≅ (g i).object)
    (s t : List M) :
    (cutIso e (s ++ t)).hom ≫ (cutAppendIso g s t).hom =
      (cutAppendIso f s t).hom ≫ ((cutIso e s).hom ⊗ₘ (cutIso e t).hom) := by
  induction s with
  | nil =>
    change _ ≫ (λ_ _).inv = (λ_ _).inv ≫ (𝟙 _ ⊗ₘ _)
    rw [id_tensorHom, leftUnitor_inv_naturality]
    rfl
  | cons a s ih =>
    change ((e a).hom ⊗ₘ (cutIso e (s ++ t)).hom) ≫
      ((g a).object ◁ (cutAppendIso g s t).hom ≫ (α_ _ _ _).inv) =
      ((f a).object ◁ (cutAppendIso f s t).hom ≫ (α_ _ _ _).inv) ≫
      (((e a).hom ⊗ₘ (cutIso e s).hom) ⊗ₘ (cutIso e t).hom)
    rw [tensorHom_comp_whiskerLeft_assoc, ih, ← whiskerLeft_comp_tensorHom,
      Category.assoc, associator_inv_naturality, Category.assoc]

/-- The tensor product of two morphisms on marked cuts, using their horizontal order. -/
def cutTensor {f : M → SignedColor C} {s t u v : List M}
    (a : cutObject f s ⟶ cutObject f t) (b : cutObject f u ⟶ cutObject f v) :
    cutObject f (s ++ u) ⟶ cutObject f (t ++ v) :=
  (cutAppendIso f s u).hom ≫ (a ⊗ₘ b) ≫ (cutAppendIso f t v).inv

/-- Juxtaposition preserves intertwining of the two evaluations. -/
theorem cutTensor_naturality {f g : M → SignedColor C} (e : ∀ i, (f i).object ≅ (g i).object)
    {s t u v : List M} {a : cutObject f s ⟶ cutObject f t} {b : cutObject f u ⟶ cutObject f v}
    {a' : cutObject g s ⟶ cutObject g t} {b' : cutObject g u ⟶ cutObject g v}
    (ha : a ≫ (cutIso e t).hom = (cutIso e s).hom ≫ a')
    (hb : b ≫ (cutIso e v).hom = (cutIso e u).hom ≫ b') :
    cutTensor a b ≫ (cutIso e (t ++ v)).hom = (cutIso e (s ++ u)).hom ≫ cutTensor a' b' := by
  rw [← cancel_mono (cutAppendIso g t v).hom]
  simp only [cutTensor, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [cutIso_append_hom, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (cutIso e (s ++ u)).hom, cutIso_append_hom, Category.assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ha, hb]

end Turaev94.KirbyCalculus
