/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.StrandPass

/-!
# Inverses of block twists in the coupon belt relation

The crossing of one strand with a block transports both the strand twist
and the twist of the remaining block. This gives cancellation for both
orders of full twists on any signed boundary. Conjugating the defining
coupon belt relation gives the belt word with the reverse winding.
-/

@[expose] public section

namespace Turaev94.WordBoundary

open CategoryTheory MonoidalCategory ExactPairing RibbonWord SignedColor

private theorem across_endomorphism {M : Type*} [Category* M] [MonoidalCategory M] {X U V : M}
    (θ : X ⟶ X) (f : X ⊗ U ⟶ U ⊗ X) (g : X ⊗ V ⟶ V ⊗ X)
    (hf : θ ▷ U ≫ f = f ≫ U ◁ θ) (hg : θ ▷ V ≫ g = g ≫ V ◁ θ) :
    θ ▷ (U ⊗ V) ≫ across X U V f g = across X U V f g ≫ (U ⊗ V) ◁ θ := by
  unfold across
  calc
    _ = 𝟙 _ ⊗≫ (θ ▷ U ≫ f) ▷ V ⊗≫ U ◁ g ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ▷ V ⊗≫ U ◁ (θ ▷ V ≫ g) ⊗≫ 𝟙 _ := by rw [hf]; monoidal
    _ = _ := by rw [hg]; monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private def turn (σ : CrossingSign) (a : SignedColor C) : strand true a ⟶ strand true a :=
  ofWord true (strandTwist σ a)

private def blockTurn (σ : CrossingSign) (s : List (SignedColor C)) :
    (⟨s⟩ : WordBoundary C true) ⟶ ⟨s⟩ := ofWord true (fullTwist σ s)

private theorem turn_up (σ : CrossingSign) (V : C) :
    turn σ (up V) = rightAdjointMate (turn σ (down V)) := by
  let X := strand true (down V)
  let D := strand true (up V)
  let f := turn σ (down V)
  change D ◁ η_ X D ≫ (D ◁ f) ▷ D ≫ ε_ X D ▷ D =
    𝟙 _ ≫ D ◁ η_ X D ≫ D ◁ (f ▷ D) ≫ 𝟙 _ ≫ ε_ X D ▷ D ≫ 𝟙 _
  have whisk : (D ◁ f) ▷ D = D ◁ (f ▷ D) := by
    exact (ofWord_eq_iff ..).mpr (.tensorAssoc (.id [up V]) (twist σ V) (.id [up V]))
  rw [whisk]
  repeat' first | erw [Category.id_comp] | erw [Category.comp_id]
  rfl

private theorem turn_cancel (σ : CrossingSign) (a : SignedColor C) : turn σ a ≫ turn σ.reverse a = 𝟙 _ := by
  have down_cancel (p : CrossingSign) (V : C) : turn p (down V) ≫ turn p.reverse (down V) = 𝟙 _ := by
    cases p with
    | pos => exact (ofWord_eq_iff ..).mpr (.tangle (.twistPosNeg V))
    | neg => exact (ofWord_eq_iff ..).mpr (.tangle (.twistNegPos V))
  cases a with
  | down V => exact down_cancel σ V
  | up V =>
    rw [turn_up, turn_up, ← comp_rightAdjointMate]
    cases σ <;> exact (congrArg rightAdjointMate (down_cancel _ V)).trans rightAdjointMate_id

private theorem turn_rightPass (p σ : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) :
    turn p a ▷ (⟨s⟩ : WordBoundary C true) ≫ rightPass true σ a s =
      rightPass true σ a s ≫ (⟨s⟩ : WordBoundary C true) ◁ turn p a := by
  induction s with
  | nil =>
    change (turn p a ▷ (𝟙_ _)) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙_ _) ◁ turn p a
    erw [Category.comp_id, Category.id_comp]
    exact (ofWord_eq_iff ..).mpr ((WordEquiv.tensorUnitRight (strandTwist p a)).trans (WordEquiv.tensorUnitLeft _).symm)
  | cons b s ih =>
    rw [rightPass_cons]
    refine across_endomorphism (turn p a) (swap true σ a b) (rightPass true σ a s) ?_ ih
    have h := (passes_word (mode := true) σ.reverse b (strandTwist p a) (.inr rfl)).leftPass_naturality
    rw [leftPass_singleton] at h
    cases σ <;> exact h

private theorem turns_rightPass (p σ : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) :
    (turn p a ⊗ₘ blockTurn p s) ≫ rightPass true σ a s =
      rightPass true σ a s ≫ (blockTurn p s ⊗ₘ turn p a) := by
  have tail : rightPass true σ a s ≫ blockTurn p s ▷ strand true a =
      strand true a ◁ blockTurn p s ≫ rightPass true σ a s :=
    passes_word _ _ _ (.inr rfl)
  rw [tensorHom_def, Category.assoc, ← tail, ← Category.assoc, turn_rightPass, Category.assoc, ← tensorHom_def']

private theorem blockTurn_cancel (σ : CrossingSign) (s : List (SignedColor C)) :
    blockTurn σ s ≫ blockTurn σ.reverse s = 𝟙 _ := by
  induction s with
  | nil => exact Category.id_comp _
  | cons a s ih =>
    let A := strand true a
    let S := (⟨s⟩ : WordBoundary C true)
    let P := turn σ a ⊗ₘ blockTurn σ s
    let N := turn σ.reverse a ⊗ₘ blockTurn σ.reverse s
    let N' := blockTurn σ.reverse s ⊗ₘ turn σ.reverse a
    obtain ⟨i, hi, ki⟩ := exists_pass_iso (mode := true) σ a s
    obtain ⟨j, hj, kj⟩ := exists_pass_iso (mode := true) σ.reverse a s
    have kj' : j.inv = leftPass true σ a s := by cases σ <;> exact kj
    have commute (l : A ⊗ S ≅ S ⊗ A) (h : N ≫ l.hom = l.hom ≫ N') :
        l.inv ≫ N = N' ≫ l.inv := by
      apply (cancel_epi l.hom).mp
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have moveI : i.hom ≫ N' = N ≫ i.hom := hi ▸ (turns_rightPass σ.reverse σ a s).symm
    have moveJ : j.inv ≫ N = N' ≫ j.inv := commute j (hj ▸ turns_rightPass σ.reverse σ.reverse a s)
    have cancel : P ≫ N = 𝟙 _ := by
      change (_ ⊗ₘ _) ≫ (_ ⊗ₘ _) = _
      rw [tensorHom_comp_tensorHom, turn_cancel, ih, id_tensorHom_id]
    change (P ≫ rightPass true σ a s ≫ leftPass true σ a s) ≫ N ≫
      rightPass true σ.reverse a s ≫ leftPass true σ.reverse a s = _
    rw [← hi, ← kj', ← hj, ← ki]
    calc
      _ = P ≫ i.hom ≫ (j.inv ≫ N) ≫ j.hom ≫ i.inv := by simp only [Category.assoc]
      _ = (P ≫ N) ≫ i.hom ≫ i.inv := by
        rw [moveJ, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc i.hom, moveI]
        simp only [Category.assoc]
      _ = _ := by rw [cancel, Iso.hom_inv_id, Category.id_comp]; rfl

/-- The positive and negative belt words both reduce to the original coupon
for every choice of signed input and output lists. -/
theorem _root_.Turaev94.WordEquiv.coupon_belt (σ : CrossingSign)
    {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t) :
    WordEquiv true ((fullTwist σ s).comp ((ofGenerator (.coupon f)).comp (fullTwist σ.reverse t)))
      (ofGenerator (.coupon f)) := by
  cases σ with
  | neg => exact .coupon rfl (.belt f)
  | pos =>
    let k := ofWord true (ofGenerator (.coupon f))
    have belt : blockTurn .neg s ≫ k ≫ blockTurn .pos t = k := (ofWord_eq_iff ..).mpr (.coupon rfl (.belt f))
    apply (ofWord_eq_iff ..).mp
    change blockTurn .pos s ≫ k ≫ blockTurn .neg t = k
    calc
      _ = blockTurn .pos s ≫ (blockTurn .neg s ≫ k ≫ blockTurn .pos t) ≫ blockTurn .neg t := by rw [belt]
      _ = (blockTurn .pos s ≫ blockTurn .neg s) ≫ k ≫ (blockTurn .pos t ≫ blockTurn .neg t) := by
        simp only [Category.assoc]
      _ = _ := by erw [blockTurn_cancel .pos s, blockTurn_cancel .pos t, Category.id_comp, Category.comp_id]

end Turaev94.WordBoundary
