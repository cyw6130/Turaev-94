/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations

/-!
# The monoidal category of ribbon words modulo local moves

Using the quotient hom sets lets one bend strands by Mathlib's exact pairings.
The associator and unitors are transports of ordered lists.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory RibbonWord

universe v u

/-- An ordered signed boundary in the presentation with the indicated coupon relations. -/
structure WordBoundary (C : Type u) (coupons : Bool) where
  colors : List (SignedColor C)

namespace WordBoundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {mode : Bool}

/-- The setoid of derivable equivalence of typed words. -/
def wordSetoid (mode : Bool) (s t : List (SignedColor C)) : Setoid (RibbonWord s t) where
  r := WordEquiv mode
  iseqv := ⟨.refl, .symm, .trans⟩

instance : Category (WordBoundary C mode) where
  Hom a b := Quotient (wordSetoid mode a.colors b.colors)
  id a := ⟦RibbonWord.id a.colors⟧
  comp := Quotient.map₂ RibbonWord.comp (fun _ _ h _ _ k ↦ WordEquiv.comp h k)
  id_comp := by rintro _ _ ⟨f⟩; exact Quotient.sound (WordEquiv.idComp f)
  comp_id := by rintro _ _ ⟨f⟩; exact Quotient.sound (WordEquiv.compId f)
  assoc := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound (WordEquiv.assoc f g h)

/-- The morphism represented by a ribbon word. -/
def ofWord (mode : Bool) {s t : List (SignedColor C)} (w : RibbonWord s t) :
    (⟨s⟩ : WordBoundary C mode) ⟶ ⟨t⟩ := ⟦w⟧

theorem ofWord_eq_iff {s t : List (SignedColor C)} (f g : RibbonWord s t) :
    ofWord mode f = ofWord mode g ↔ WordEquiv mode f g := Quotient.eq

/-- Horizontal juxtaposition on equivalence classes. -/
def tensorMap {a b c d : WordBoundary C mode} (f : a ⟶ b) (g : c ⟶ d) :
    (⟨a.colors ++ c.colors⟩ : WordBoundary C mode) ⟶ ⟨b.colors ++ d.colors⟩ :=
  Quotient.map₂ RibbonWord.tensor (fun _ _ h _ _ k ↦ WordEquiv.tensor h k) f g

omit [Category C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mk_eq {a b : List (SignedColor C)} (h : a = b) :
    (⟨a⟩ : WordBoundary C mode) = ⟨b⟩ := congrArg WordBoundary.mk h

instance : MonoidalCategoryStruct (WordBoundary C mode) where
  tensorObj a b := ⟨a.colors ++ b.colors⟩
  whiskerLeft a _ _ f := tensorMap (𝟙 a) f
  whiskerRight f a := tensorMap f (𝟙 a)
  tensorHom := tensorMap
  tensorUnit := ⟨[]⟩
  associator a b c := eqToIso (mk_eq (List.append_assoc a.colors b.colors c.colors))
  leftUnitor _ := Iso.refl _
  rightUnitor a := eqToIso (mk_eq (List.append_nil a.colors))

theorem naturality {s t s' t' : List (SignedColor C)} (hs : s = s') (ht : t = t')
    (f : RibbonWord s t) (g : RibbonWord s' t') (h : WordEquiv mode (f.castBoundary hs ht) g) :
    ofWord mode f ≫ eqToHom (mk_eq ht) = eqToHom (mk_eq hs) ≫ ofWord mode g := by
  subst s' t'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (ofWord_eq_iff ..).mpr h

theorem tensor_id (a b : WordBoundary C mode) :
    tensorMap (𝟙 a) (𝟙 b) = 𝟙 (a ⊗ b) := Quotient.sound (WordEquiv.tensorId ..)

theorem tensor_eqToHom {a b c d : WordBoundary C mode} (h : a = b) (k : c = d) :
    tensorMap (eqToHom h) (eqToHom k) = eqToHom (congrArg₂ (· ⊗ ·) h k) := by
  subst b d
  exact tensor_id _ _

instance : MonoidalCategory (WordBoundary C mode) := MonoidalCategory.ofTensorHom
  tensor_id (by intros; rfl) (by intros; rfl)
  (by rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨k⟩; exact Quotient.sound (WordEquiv.interchange f h g k).symm)
  (by rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩; exact naturality _ _ _ _ (.tensorAssoc f g h))
  (by rintro _ _ ⟨f⟩; exact naturality rfl rfl _ _ (.tensorUnitLeft f))
  (by rintro _ _ ⟨f⟩; exact naturality _ _ _ _ (.tensorUnitRight f))
  (by
    intro w x y z
    let a (i j k : WordBoundary C mode) : (i ⊗ j) ⊗ k = i ⊗ (j ⊗ k) :=
      mk_eq (List.append_assoc ..)
    change tensorMap (eqToHom (a w x y)) (eqToHom rfl) ≫ eqToHom (a w (x ⊗ y) z) ≫
      tensorMap (eqToHom rfl) (eqToHom (a x y z)) = eqToHom (a (w ⊗ x) y z) ≫ eqToHom (a w x (y ⊗ z))
    simp only [tensor_eqToHom, eqToHom_trans])
  (by
    intro x y
    change eqToHom (mk_eq (List.append_assoc x.colors [] y.colors)) ≫
      tensorMap (eqToHom rfl) (eqToHom rfl) = tensorMap (eqToHom (mk_eq (List.append_nil x.colors))) (eqToHom rfl)
    simp only [tensor_eqToHom, eqToHom_trans])

/-- A singleton signed boundary. -/
def strand (mode : Bool) (a : SignedColor C) : WordBoundary C mode := ⟨[a]⟩

instance (V : C) : ExactPairing (strand mode (.down V)) (strand mode (.up V)) where
  coevaluation' := ofWord mode (cup V)
  evaluation' := ofWord mode (cap V)
  coevaluation_evaluation' := by
    exact Quotient.sound (((WordEquiv.refl _).comp (WordEquiv.idComp _)).trans
      ((WordEquiv.tangle (.snakeUp V)).trans (WordEquiv.idComp _).symm))
  evaluation_coevaluation' := by
    exact Quotient.sound (((WordEquiv.refl _).comp (WordEquiv.idComp _)).trans
      ((WordEquiv.tangle (.snakeDown V)).trans (WordEquiv.idComp _).symm))

instance (V : C) : HasRightDual (strand mode (.down V)) where
  rightDual := strand mode (.up V)

end WordBoundary

end Turaev94
