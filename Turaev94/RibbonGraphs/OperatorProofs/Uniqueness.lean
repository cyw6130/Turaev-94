/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.OperatorProofs.Evaluation
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Strict uniqueness of the normalized ribbon functor

Induction using the normalized generators of I.2.5 reduces the negative and mixed
generators to two-sided inverses. Functors preserve these inverses, and naturality
of the normalized tensorators propagates equality through horizontal juxtaposition.
-/

@[expose] public section

namespace Turaev94.OperatorProofs

open CategoryTheory RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Induction on ribbon words using the normalized generators of I.2.5. The two
mixed generators are inverses to the expanded mixed crossings of I.(3.1.b). -/
theorem induction_defining {p : ∀ {a b : List (SignedColor C)}, RibbonWord a b → Prop}
    (identity : ∀ a, p (.id a))
    (generator : ∀ {a b} (g : RibbonGenerator a b), g.IsDefining → p (.ofGenerator g))
    (stack : ∀ {a b c} (f : RibbonWord a b) (g : RibbonWord b c), p f → p g → p (f.comp g))
    (tensor : ∀ {a b c d} (f : RibbonWord a b) (g : RibbonWord c d), p f → p g → p (f.tensor g))
    (inverse : ∀ {a b} (f : RibbonWord a b) (g : RibbonWord b a),
      FundamentalRelation (f.comp g) (.id a) → FundamentalRelation (g.comp f) (.id b) → p f → p g)
    {s t} (w : RibbonWord s t) : p w := by
  have cross (sign : CrossingSign) (V W : C) : p (xCross sign V W) := by
    cases sign with
    | pos => exact generator _ trivial
    | neg =>
      exact inverse (xCross .pos W V) _ (.crossPosNeg W V) (.crossNegPos V W)
        (generator _ trivial)
  have mixed (sign : CrossingSign) (V W : C) : p (y sign V W) := by
    refine stack _ _ (tensor _ _ (identity _) (generator _ trivial)) ?_
    exact stack _ _ (tensor _ _ (tensor _ _ (identity _) (cross sign W V)) (identity _))
      (tensor _ _ (generator _ trivial) (identity _))
  induction w with
  | id s => exact identity s
  | comp f g hf hg => exact stack f g hf hg
  | tensor f g hf hg => exact tensor f g hf hg
  | ofGenerator e =>
    cases e with
    | x sign V W => exact cross sign V W
    | z sign V W =>
      exact inverse (y sign.reverse W V) _ (.mixedRight sign V W) (.mixedLeft sign V W)
        (mixed sign.reverse W V)
    | twist sign V =>
      cases sign with
      | pos => exact generator _ trivial
      | neg => exact inverse (twist .pos V) _ (.twistPosNeg V) (.twistNegPos V) (generator _ trivial)
    | cup | cap | coupon => exact generator _ trivial

end Turaev94.OperatorProofs

namespace Turaev94.OperatorProofs

open CategoryTheory MonoidalCategory TauCeti

private theorem inv_heq {A : Type*} [Category* A] {a b c d : A}
    (i : a ≅ b) (j : c ≅ d) (ha : a = c) (hb : b = d) (h : HEq i.hom j.hom) :
    HEq i.inv j.inv := by
  subst c d
  exact heq_of_eq (congrArg Iso.inv (Iso.ext (eq_of_heq h)))

private theorem map_heq {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {a b c d : A} {f : a ⟶ b} {g : c ⟶ d} (ha : a = c) (hb : b = d) (h : HEq f g) :
    HEq (F.map f) (F.map g) := by
  subst c d
  exact heq_of_eq (congrArg F.map (eq_of_heq h))

private theorem tensor_heq {B : Type*} [Category* B] [MonoidalCategory B]
    {a b c d a' b' c' d' : B} {f : a ⟶ b} {g : c ⟶ d} {f' : a' ⟶ b'} {g' : c' ⟶ d'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst a' b' c' d'
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem map_tensor_heq {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] [MonoidalCategory B] (F G : A ⥤ B) [F.Monoidal] [G.Monoidal]
    (obj : ∀ x, F.obj x = G.obj x)
    (μ : ∀ x y, HEq (Functor.Monoidal.μIso F x y).hom (Functor.Monoidal.μIso G x y).hom)
    {a b c d : A} (f : a ⟶ b) (g : c ⟶ d)
    (hf : HEq (F.map f) (G.map f)) (hg : HEq (F.map g) (G.map g)) :
    HEq (F.map (f ⊗ₘ g)) (G.map (f ⊗ₘ g)) := by
  have objTensor (x y : A) : F.obj x ⊗ F.obj y = G.obj x ⊗ G.obj y := by rw [obj x, obj y]
  rw [Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor]
  refine heq_comp (obj _) (objTensor _ _) (obj _) ?_ ?_
  · exact inv_heq _ _ (objTensor _ _) (obj _) (μ a c)
  · exact heq_comp (objTensor _ _) (objTensor _ _) (obj _)
      (tensor_heq (obj a) (obj b) (obj c) (obj d) hf hg) (μ b d)

universe u v

namespace PresentedArrows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [cat : Category.{max u v} (RibbonGraphCat C)] (P : PresentedArrows C)

/-- Two-sided cancellation in the word presentation gives an isomorphism in the geometric
category whose inverse is represented by the inverse word. -/
def isoOfRelations {s t : RibbonGraphCat C} (f : RibbonWord s t) (g : RibbonWord t s)
    (h : FundamentalRelation (f.comp g) (.id s)) (k : FundamentalRelation (g.comp f) (.id t)) :
    s ≅ t where
  hom := P.arrow f
  inv := P.arrow g
  hom_inv_id := (P.comp f g).symm.trans (((P.eq_iff _ _).mpr (.tangle h)).trans (P.id s))
  inv_hom_id := (P.comp g f).symm.trans (((P.eq_iff _ _).mpr (.tangle k)).trans (P.id t))

variable [MonoidalCategory (RibbonGraphCat C)]

/-- Two monoidal functors with the same object map and tensorators are equal as functors
when they agree on the defining generators. -/
theorem functor_eq_of_defining (append_eq : ∀ s t : RibbonGraphCat C,
    s ⊗ t = (List.append s t : List (SignedColor C)))
    (tensor_arrow : ∀ {a b c d : RibbonGraphCat C} (f : RibbonWord a b) (g : RibbonWord c d),
      HEq (P.arrow (f.tensor g)) (P.arrow f ⊗ₘ P.arrow g))
    (F G : RibbonGraphCat C ⥤ C) [F.Monoidal] [G.Monoidal]
    (obj : ∀ s, F.obj s = G.obj s)
    (μ : ∀ s t, HEq (Functor.Monoidal.μIso F s t).hom (Functor.Monoidal.μIso G s t).hom)
    (gens : ∀ {s t : RibbonGraphCat C} (e : RibbonGenerator s t), e.IsDefining →
      HEq (F.map (P.arrow (.ofGenerator e))) (G.map (P.arrow (.ofGenerator e)))) : F = G := by
  apply Functor.hext obj
  intro s t g
  obtain ⟨w, rfl⟩ := P.surjective g
  apply induction_defining (p := fun w => HEq (F.map (P.arrow w)) (G.map (P.arrow w))) _ _ _ _ _ w
  · intro a
    erw [P.id, F.map_id, G.map_id, obj a]
  · exact gens
  · intro a b c f h hf hh
    erw [P.comp, F.map_comp, G.map_comp]
    exact heq_comp (obj _) (obj _) (obj _) hf hh
  · intro a b c d f h hf hh
    have e := tensor_arrow f h
    exact (map_heq F (append_eq a c).symm (append_eq b d).symm e).trans
      ((map_tensor_heq F G obj μ _ _ hf hh).trans
        (map_heq G (append_eq a c).symm (append_eq b d).symm e).symm)
  · intro a b f g h k hf
    let i := P.isoOfRelations f g h k
    exact inv_heq (F.mapIso i) (G.mapIso i) (obj a) (obj b) hf

end PresentedArrows

end Turaev94.OperatorProofs
