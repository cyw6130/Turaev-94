/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BlockBending

/-!
# Oriented third Reidemeister moves

Bend the leftmost strand of a braid relation using an exact pairing. To bend
one of the other strands, first read the same relation from a neighboring
vertex of the six possible horizontal orders. This uses only inverse crossings.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The two resolutions of the triple point, with the orientations of the three cores. -/
def orientedTriple (rightFirst : Bool) (a b c : SignedColor C) : RibbonWord [a,b,c] [c,b,a] :=
  if rightFirst then
    ((id [a]).tensor (crossing .pos b c)).comp
      (((crossing .pos a c).tensor (id [b])).comp ((id [c]).tensor (crossing .pos a b)))
  else
    ((crossing .pos a b).tensor (id [c])).comp
      (((id [b]).tensor (crossing .pos a c)).comp ((crossing .pos b c).tensor (id [a])))

end Turaev94.RibbonWord

namespace Turaev94.WordBoundary

open CategoryTheory MonoidalCategory RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {mode : Bool}

private def swapIso (mode : Bool) (p : CrossingSign) (a b : SignedColor C) :
    strand mode a ⊗ strand mode b ≅ strand mode b ⊗ strand mode a :=
  ⟨swap mode p a b, swap mode p.reverse b a, swap_cancel .., by cases p <;> exact swap_cancel ..⟩

private def first (mode : Bool) (p : CrossingSign) (a b c : SignedColor C) :
    (⟨[a,b,c]⟩ : WordBoundary C mode) ≅ ⟨[b,a,c]⟩ := whiskerRightIso (swapIso mode p a b) (strand mode c)

private def last (mode : Bool) (p : CrossingSign) (a b c : SignedColor C) :
    (⟨[a,b,c]⟩ : WordBoundary C mode) ≅ ⟨[a,c,b]⟩ := whiskerLeftIso (strand mode a) (swapIso mode p b c)

private def Braid (mode : Bool) (p q r : CrossingSign) (a b c : SignedColor C) : Prop :=
  (first mode p a b c).hom ≫ (last mode q b a c).hom ≫ (first mode r b c a).hom =
    (last mode r a b c).hom ≫ (first mode q a c b).hom ≫ (last mode p c a b).hom

private theorem rotate_first {p q r : CrossingSign} {a b c : SignedColor C}
    (h : Braid mode p q r a b c) : Braid mode p.reverse r q b a c := by
  let i := first mode p a b c
  let j := last mode p c a b
  change i.inv ≫ _ ≫ _ = _ ≫ _ ≫ j.inv
  apply (cancel_epi i.hom).mp
  apply (cancel_mono j.hom).mp
  simpa only [Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] using! h.symm

private theorem rotate_last {p q r : CrossingSign} {a b c : SignedColor C}
    (h : Braid mode p q r a b c) : Braid mode q p r.reverse a c b := by
  let i := last mode r a b c
  let j := first mode r b c a
  change _ ≫ _ ≫ j.inv = i.inv ≫ _ ≫ _
  apply (cancel_epi i.hom).mp
  apply (cancel_mono j.hom).mp
  simpa only [Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] using! h.symm

private theorem braid_square (p q r : CrossingSign) (a b c : SignedColor C) :
    Braid mode p q r a b c ↔
      across _ _ _ (swap mode p a b) (swap mode q a c) ≫ swap mode r b c ▷ strand mode a =
        strand mode a ◁ swap mode r b c ≫ across _ _ _ (swap mode q a c) (swap mode p a b) := by
  let i := first mode p a b c
  let j := last mode q b a c
  let k := first mode r b c a
  let l := last mode r a b c
  let m := first mode q a c b
  let n := last mode p c a b
  change (i.hom ≫ j.hom ≫ k.hom = l.hom ≫ m.hom ≫ n.hom) ↔
    (𝟙 _ ≫ i.hom ≫ 𝟙 _ ≫ j.hom ≫ 𝟙 _) ≫ k.hom = l.hom ≫ (𝟙 _ ≫ m.hom ≫ 𝟙 _ ≫ n.hom ≫ 𝟙 _)
  simp only [Category.id_comp, Category.comp_id, Category.assoc]

private theorem bend_first {p q r : CrossingSign} {V : C} {a b : SignedColor C}
    (h : Braid mode p q r (down V) a b) : Braid mode p q r (up V) a b := by
  let X := strand mode (down V)
  let D := strand mode (up V)
  let A := strand mode a
  let B := strand mode b
  let f := swapIso mode p (down V) a
  let g := swapIso mode q (down V) b
  let k := swap mode r a b
  let i := (α_ X A B).symm ≪≫ whiskerRightIso f B ≪≫ α_ A X B ≪≫ whiskerLeftIso A g ≪≫ (α_ A B X).symm
  let j := (α_ X B A).symm ≪≫ whiskerRightIso g A ≪≫ α_ B X A ≪≫ whiskerLeftIso B f ≪≫ (α_ B A X).symm
  have nat : i.hom ≫ k ▷ X = X ◁ k ≫ j.hom := (braid_square ..).mp h
  have inv : k ▷ X ≫ j.inv = i.inv ≫ X ◁ k := by
    apply (cancel_epi i.hom).mp
    rw [← Category.assoc, nat, Category.assoc, j.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have straight : k ▷ X ≫ backAcross X B A g.inv f.inv = backAcross X A B f.inv g.inv ≫ X ◁ k := by
    simpa only [i, j, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
      Category.assoc, backAcross] using inv
  apply (braid_square ..).mpr
  rw [pass_single_up, pass_single_up, bendCrossing_across, bendCrossing_across]
  exact (bendCrossing_naturality (D := D) _ _ k straight).symm

private theorem bend_middle {p q r : CrossingSign} {V : C} {a b : SignedColor C}
    (h : Braid mode p q r a (down V) b) : Braid mode p q r a (up V) b := by
  have e := rotate_first (bend_first (rotate_first h))
  cases p <;> exact e

private theorem bend_last {p q r : CrossingSign} {V : C} {a b : SignedColor C}
    (h : Braid mode p q r a b (down V)) : Braid mode p q r a b (up V) := by
  have e := rotate_last (bend_middle (rotate_last h))
  cases r <;> exact e

private theorem braid_pos (mode : Bool) (a b c : SignedColor C) : Braid mode .pos .pos .pos a b c := by
  have base (V W U : C) : Braid mode .pos .pos .pos (down V) (down W) (down U) :=
    ((ofWord_eq_iff ..).mpr (WordEquiv.tangle (.yangBaxter V W U))).symm
  have third (V W : C) : Braid mode .pos .pos .pos (down V) (down W) c := by
    cases c with
    | down U => exact base V W U
    | up U => exact bend_last (base V W U)
  have second (V : C) : Braid mode .pos .pos .pos (down V) b c := by
    cases b with
    | down W => exact third V W
    | up W => exact bend_middle (third V W)
  cases a with
  | down V => exact second V
  | up V => exact bend_first (second V)

/-- The two resolutions agree with either depth order of the third crossing when
the moving strand passes both branches on the same side. -/
theorem rightPass_crossing (σ τ : CrossingSign) (a b c : SignedColor C) :
    across _ _ _ (swap mode σ a b) (swap mode σ a c) ≫ swap mode τ b c ▷ strand mode a =
      strand mode a ◁ swap mode τ b c ≫ across _ _ _ (swap mode σ a c) (swap mode σ a b) := by
  apply (braid_square ..).mp
  cases σ <;> cases τ
  · exact braid_pos ..
  · exact rotate_last (braid_pos mode a c b)
  · exact rotate_first (rotate_last (braid_pos mode b c a))
  · exact rotate_last (rotate_first (rotate_last (braid_pos mode c b a)))

/-- All eight core orientations of the two resolutions of a triple point. -/
theorem _root_.Turaev94.WordEquiv.orientedTriple (mode : Bool) (a b c : SignedColor C) :
    WordEquiv mode (orientedTriple true a b c) (orientedTriple false a b c) :=
  (ofWord_eq_iff ..).mp (braid_pos mode a b c).symm

end Turaev94.WordBoundary
