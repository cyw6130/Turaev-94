/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Category

/-!
# Uniqueness of the category of colored ribbon graphs

The common geometric hom family identifies the two quivers. After this identification
the vertical tangles determine the identity field, and existence of a stacked surface
for every pair of representatives determines the composition field.
-/

@[expose] public section

namespace Turaev94.OperatorProofs

open CategoryTheory RibbonGraphs

universe u v

private theorem category_ext {R : Type u} (A B : Category.{v} R)
    (hom : A.toQuiver.Hom = B.toQuiver.Hom)
    (ids : ∀ s, HEq (A.id s) (B.id s))
    (comps : ∀ {r s t : R} (f : A.toQuiver.Hom r s) (g : A.toQuiver.Hom s t)
      (f' : B.toQuiver.Hom r s) (g' : B.toQuiver.Hom s t),
      HEq f f' → HEq g g' → HEq (A.comp f g) (B.comp f' g')) : A = B := by
  obtain @⟨@⟨⟨ha⟩, ia, ca⟩, _, _, _⟩ := A
  obtain @⟨@⟨⟨hb⟩, ib, cb⟩, _, _, _⟩ := B
  change ha = hb at hom
  subst hb
  have hi : ia = ib := funext fun s => eq_of_heq (ids s)
  have hc : @ca = @cb := by
    funext r s t f g
    exact eq_of_heq (comps f g f g HEq.rfl HEq.rfl)
  subst ib
  cases hc
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The geometric identity and composition laws determine the entire category structure. -/
theorem category_eq_of_stacking (A B : Category.{max u v} (RibbonGraphCat C))
    (ha : ∀ s t, A.toQuiver.Hom s t = RibbonGraphHom C s t)
    (hb : ∀ s t, B.toQuiver.Hom s t = RibbonGraphHom C s t)
    (ia : ∀ s, cast (ha s s).symm (verticalTangle s).val.isotopyClass = A.id s)
    (ib : ∀ s, cast (hb s s).symm (verticalTangle s).val.isotopyClass = B.id s)
    (hasStack : ∀ (r s t : RibbonGraphCat C) (G : ColoredRibbonSurface C r s)
      (H : ColoredRibbonSurface C s t),
      ∃ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L))
    (ca : ∀ (r s t : RibbonGraphCat C) (G : ColoredRibbonSurface C r s)
      (H : ColoredRibbonSurface C s t) (L : ColoredRibbonSurface C r t),
      Nonempty (StackedRepresentative G H L) → cast (ha r t).symm L.isotopyClass =
        A.comp (cast (ha r s).symm G.isotopyClass) (cast (ha s t).symm H.isotopyClass))
    (cb : ∀ (r s t : RibbonGraphCat C) (G : ColoredRibbonSurface C r s)
      (H : ColoredRibbonSurface C s t) (L : ColoredRibbonSurface C r t),
      Nonempty (StackedRepresentative G H L) → cast (hb r t).symm L.isotopyClass =
        B.comp (cast (hb r s).symm G.isotopyClass) (cast (hb s t).symm H.isotopyClass)) :
    A = B := by
  apply category_ext A B (funext fun s => funext fun t => (ha s t).trans (hb s t).symm)
  · intro s
    rw [← ia, ← ib]
    exact (cast_heq ..).trans (cast_heq ..).symm
  · intro r s t f g f' g' hf hg
    obtain ⟨G, hG⟩ := Quotient.exists_rep (cast (ha r s) f)
    obtain ⟨H, hH⟩ := Quotient.exists_rep (cast (ha s t) g)
    obtain ⟨L, hL⟩ := hasStack r s t G H
    change G.isotopyClass = _ at hG
    change H.isotopyClass = _ at hH
    have repr {X Y Z : Type _} {x : X} {y : Y} {z : Z} (h : X = Z) (k : Y = Z)
        (e : z = cast h x) (p : HEq x y) : cast k.symm z = y :=
      eq_of_heq ((cast_heq ..).trans ((heq_of_eq e).trans ((cast_heq ..).trans p)))
    rw [← repr (ha r s) (ha r s) hG HEq.rfl, ← repr (ha s t) (ha s t) hH HEq.rfl, ← ca _ _ _ G H L hL,
      ← repr (ha r s) (hb r s) hG hf, ← repr (ha s t) (hb s t) hH hg, ← cb _ _ _ G H L hL]
    exact (cast_heq ..).trans (cast_heq ..).symm

end Turaev94.OperatorProofs
