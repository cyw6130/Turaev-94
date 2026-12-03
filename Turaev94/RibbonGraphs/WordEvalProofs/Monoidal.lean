/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations

/-!
# Coherence of ordered boundary tensors

Splitting a boundary at two cuts is independent of the order of splitting,
up to the associator. The transports record associativity and the right unit
of list append, which are propositional equalities of boundaries.
-/

@[expose] public section

namespace Turaev94.WordEvalProofs

open CategoryTheory MonoidalCategory TauCeti RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C]

private theorem tensorHom_split_right {X Y A A' B B' : C} (f : X ⟶ Y) (i : A ≅ A')
    (k : A' ⟶ B') (j : B ≅ B') :
    (f ⊗ₘ (i.hom ≫ k ≫ j.inv)) ≫ Y ◁ j.hom = X ◁ i.hom ≫ (f ⊗ₘ k) := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

private theorem tensorHom_split_left {X Y A A' B B' : C} (f : X ⟶ Y) (i : A ≅ A')
    (k : A' ⟶ B') (j : B ≅ B') :
    ((i.hom ≫ k ≫ j.inv) ⊗ₘ f) ≫ j.hom ▷ Y = i.hom ▷ X ≫ (k ⊗ₘ f) := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

variable [RightRigidCategory C]

private theorem boundary_cons_transport (a : SignedColor C) {r s : List (SignedColor C)}
    (h : r = s) :
    eqToHom (congrArg boundaryObject (congrArg (a :: ·) h)) =
      a.object ◁ eqToHom (congrArg boundaryObject h) := by
  subst s
  simp [boundaryObject]
  rfl

private theorem boundary_append_assoc (a b c : List (SignedColor C)) :
    eqToHom (congrArg boundaryObject (List.append_assoc a b c)) ≫
      (boundaryAppendIso a (b ++ c)).hom ≫ boundaryObject a ◁ (boundaryAppendIso b c).hom =
    (boundaryAppendIso (a ++ b) c).hom ≫
      (boundaryAppendIso a b).hom ▷ boundaryObject c ≫
        (α_ (boundaryObject a) (boundaryObject b) (boundaryObject c)).hom := by
  induction a with
  | nil =>
    dsimp only [List.nil_append, boundaryAppendIso, boundaryObject, Iso.symm, eqToHom_refl]
    monoidal
  | cons x r ih =>
    dsimp only [List.cons_append, boundaryAppendIso, boundaryObject, Iso.trans, Iso.symm,
      whiskerLeftIso]
    erw [boundary_cons_transport x (List.append_assoc r b c)]
    have h := congrArg (fun k : boundaryObject ((r ++ b) ++ c) ⟶
        boundaryObject r ⊗ boundaryObject b ⊗ boundaryObject c =>
      x.object ◁ k ⊗≫ 𝟙 ((x.object ⊗ boundaryObject r) ⊗ boundaryObject b ⊗ boundaryObject c)) ih
    refine Eq.trans ?_ (h.trans ?_) <;> monoidal

private theorem boundary_append_nil (s : List (SignedColor C)) :
    eqToHom (congrArg boundaryObject (List.append_nil s)) =
      (boundaryAppendIso s []).hom ≫ (ρ_ (boundaryObject s)).hom := by
  induction s with
  | nil =>
    change 𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom
    monoidal
  | cons x r ih =>
    dsimp only [boundaryAppendIso, boundaryObject, Iso.trans, Iso.symm, whiskerLeftIso]
    erw [boundary_cons_transport x (List.append_nil r), ih]
    monoidal

variable [BraidedCategory C] [BalancedCategory C]

private theorem eval_castBoundary {s s' t t' : List (SignedColor C)}
    (hs : s = s') (ht : t = t') (w : RibbonWord s t) :
    evalWord (w.castBoundary hs ht) =
      eqToHom (congrArg boundaryObject hs.symm) ≫ evalWord w ≫
        eqToHom (congrArg boundaryObject ht) := by
  subst s' t'
  simp [castBoundary]

/-- Evaluation respects reassociation after transporting along associativity of append. -/
theorem eval_tensor_assoc {a b c d s t : List (SignedColor C)}
    (f : RibbonWord a b) (g : RibbonWord c d) (h : RibbonWord s t) :
    evalWord (((f.tensor g).tensor h).castBoundary (List.append_assoc ..) (List.append_assoc ..)) =
      evalWord (f.tensor (g.tensor h)) := by
  apply (cancel_epi (eqToHom (congrArg boundaryObject (List.append_assoc a c s)))).mp
  apply (cancel_mono (boundaryAppendIso b (d ++ t)).hom).mp
  apply (cancel_mono (boundaryObject b ◁ (boundaryAppendIso d t).hom)).mp
  simp only [eval_castBoundary, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [boundary_append_assoc b d t]
  simp only [evalWord, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_split_right,
    reassoc_of% tensorHom_split_left, associator_naturality]
  rw [reassoc_of% boundary_append_assoc]

/-- Appending an empty identity word evaluates to the original morphism after transport. -/
theorem eval_tensor_unit_right {s t : List (SignedColor C)} (f : RibbonWord s t) :
    evalWord ((f.tensor (.id [])).castBoundary (List.append_nil _) (List.append_nil _)) =
      evalWord f := by
  apply (cancel_epi (eqToHom (congrArg boundaryObject (List.append_nil s)))).mp
  simp only [eval_castBoundary, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simp only [boundary_append_nil, evalWord, Category.assoc, tensorHom_id]
  dsimp only [boundaryObject]
  simp
  erw [Iso.inv_hom_id_assoc (boundaryAppendIso t [])]
  simp

end Turaev94.WordEvalProofs
