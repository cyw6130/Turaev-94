/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ChangeOfCut

/-!
# Reading and composing words on interpreted marked boundaries

Boundary transports put each geometric word on the actual marked cut.
They preserve juxtaposition and composition, including empty cuts.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonWord TauCeti

variable {C M : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [BalancedCategory C]

/-- The two signed cuts and the word between them. -/
abbrev WordReading (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :=
  (s : List (SignedColor C)) × (t : List (SignedColor C)) × RibbonWord s t

namespace WordReading

/-- Evaluation of a geometric reading on the specified interpreted boundaries. -/
def onCut (f : M → SignedColor C) {s t : List M} (w : WordReading C)
    (hs : w.1 = s.map f) (ht : w.2.1 = t.map f) : cutObject f s ⟶ cutObject f t :=
  eqToHom (congrArg boundaryObject hs.symm) ≫ evalWord w.2.2 ≫ eqToHom (congrArg boundaryObject ht)

/-- Horizontal juxtaposition of two readings. -/
def tensor (w v : WordReading C) : WordReading C :=
  ⟨_, _, w.2.2.tensor v.2.2⟩

omit [BraidedCategory C] [BalancedCategory C] in
/-- Mapped concatenation agrees with the geometric boundary split. -/
private theorem append_hom (f : M → SignedColor C) (s t : List M) :
    (cutAppendIso f s t).hom =
    eqToHom (congrArg boundaryObject (List.map_append ..)) ≫ (boundaryAppendIso (s.map f) (t.map f)).hom := by
  induction s with
  | nil => exact (Category.id_comp _).symm
  | cons a s ih =>
    change (f a).object ◁ (cutAppendIso f s t).hom ≫ (α_ _ _ _).inv =
      eqToHom _ ≫ ((f a).object ◁ (boundaryAppendIso (s.map f) (t.map f)).hom ≫ (α_ _ _ _).inv)
    rw [ih, whiskerLeft_comp, Category.assoc]
    congr 1
    exact whiskerLeft_eqToHom _ _

theorem onCut_tensor (f : M → SignedColor C) {s t u v : List M} (w x : WordReading C)
    (hs : w.1 = s.map f) (ht : w.2.1 = t.map f) (hu : x.1 = u.map f) (hv : x.2.1 = v.map f)
    (h₁ : (w.tensor x).1 = (s ++ u).map f) (h₂ : (w.tensor x).2.1 = (t ++ v).map f) :
    (w.tensor x).onCut f h₁ h₂ = cutTensor (w.onCut f hs ht) (x.onCut f hu hv) := by
  rcases w with ⟨a,b,w⟩
  rcases x with ⟨c,d,x⟩
  dsimp only at hs ht hu hv
  subst a; subst b; subst c; subst d
  dsimp only [tensor, onCut, evalWord, cutTensor]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [append_hom]
  have hinv (l r : List M) : (cutAppendIso f l r).inv =
      (boundaryAppendIso (l.map f) (r.map f)).inv ≫ eqToHom (congrArg boundaryObject (List.map_append ..).symm) := by
    apply (cancel_epi (cutAppendIso f l r).hom).mp
    rw [Iso.hom_inv_id, append_hom, Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl]
  rw [hinv]
  simp only [Category.assoc]

/-- An identity on a mapped mark list acts as the identity of its cut object. -/
theorem onCut_id (f : M → SignedColor C) (s : List M) (b : List (SignedColor C)) (hb : b = s.map f) :
    onCut f (s := s) (t := s) ⟨b,b,.id b⟩ hb hb = 𝟙 _ := by
  subst b
  simp [onCut, evalWord]

end WordReading
end Turaev94.KirbyCalculus
