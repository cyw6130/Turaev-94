/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BentCrossings
import Turaev94.RibbonGraphs.ProjectionProofs.LocalMoves

/-!
# Bending a strand across a block

Evaluation straightens a bent crossing. Sliding the resulting cap through
successive strands identifies the bend of the whole block. This gives the
upward coupon slide by bending the downward slide of Figure I.3.1.
-/

@[expose] public section

namespace Turaev94.WordBoundary

open CategoryTheory MonoidalCategory ExactPairing RibbonWord SignedColor

section
variable {M : Type*} [Category* M] [MonoidalCategory M] {X D U V : M} [ExactPairing X D]

/-- Move a strand from the left across two consecutive blocks. -/
def across (X U V : M) (f : X ⊗ U ⟶ U ⊗ X) (g : X ⊗ V ⟶ V ⊗ X) :
    X ⊗ (U ⊗ V) ⟶ (U ⊗ V) ⊗ X :=
  (α_ _ _ _).inv ≫ f ▷ V ≫ (α_ _ _ _).hom ≫ U ◁ g ≫ (α_ _ _ _).inv

/-- Move a strand from the right across two consecutive blocks. -/
def backAcross (X U V : M) (f : U ⊗ X ⟶ X ⊗ U) (g : V ⊗ X ⟶ X ⊗ V) :
    (U ⊗ V) ⊗ X ⟶ X ⊗ (U ⊗ V) :=
  (α_ _ _ _).hom ≫ U ◁ g ≫ (α_ _ _ _).inv ≫ f ▷ V ≫ (α_ _ _ _).hom

/-- An evaluation pulled through a bent crossing recovers the original crossing. -/
theorem bendCrossing_evaluation (f : U ⊗ X ⟶ X ⊗ U) :
    bendCrossing X D U f ▷ X ≫ (α_ U D X).hom ≫ U ◁ ε_ X D ≫ (ρ_ U).hom =
      (α_ D U X).hom ≫ D ◁ f ≫ (α_ D X U).inv ≫ ε_ X D ▷ U ≫ (λ_ U).hom := by
  let w := (α_ D U X).hom ≫ D ◁ f ≫ (α_ D X U).inv ≫ ε_ X D ▷ U ≫ (λ_ U).hom
  have eq : bendCrossing X D U f = tensorRightHomEquiv (D ⊗ U) X D U w := by
    dsimp only [bendCrossing, w, tensorRightHomEquiv, Equiv.coe_fn_mk]
    monoidal
  rw [eq]
  exact (tensorRightHomEquiv (D ⊗ U) X D U).symm_apply_apply w

theorem bendCrossing_across (f : U ⊗ X ⟶ X ⊗ U) (g : V ⊗ X ⟶ X ⊗ V) :
    across D U V (bendCrossing X D U f) (bendCrossing X D V g) =
      bendCrossing X D (U ⊗ V) (backAcross X U V f g) := by
  apply (tensorRightHomEquiv _ X D _).symm.injective
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ bendCrossing X D U f ▷ V ▷ X ⊗≫
        U ◁ (bendCrossing X D V g ▷ X ≫ (α_ _ _ _).hom ≫ V ◁ ε_ X D ≫ (ρ_ V).hom) ⊗≫ 𝟙 _ := by
      unfold across
      monoidal
    _ = 𝟙 _ ⊗≫ (bendCrossing X D U f ▷ (V ⊗ X) ≫ (U ⊗ D) ◁ g) ⊗≫
        U ◁ ε_ X D ▷ V ⊗≫ 𝟙 _ := by rw [bendCrossing_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ D ◁ U ◁ g ⊗≫
        (bendCrossing X D U f ▷ X ≫ (α_ _ _ _).hom ≫ U ◁ ε_ X D ≫ (ρ_ U).hom) ▷ V ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by rw [bendCrossing_evaluation, bendCrossing_evaluation]; unfold backAcross; monoidal

theorem bendCrossing_naturality (f : U ⊗ X ⟶ X ⊗ U) (g : V ⊗ X ⟶ X ⊗ V)
    (k : U ⟶ V) (h : k ▷ X ≫ g = f ≫ X ◁ k) :
    D ◁ k ≫ bendCrossing X D V g = bendCrossing X D U f ≫ k ▷ D := by
  apply (tensorRightHomEquiv _ X D _).symm.injective
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ D ◁ k ▷ X ⊗≫
        (bendCrossing X D V g ▷ X ≫ (α_ _ _ _).hom ≫ V ◁ ε_ X D ≫ (ρ_ V).hom) := by monoidal
    _ = 𝟙 _ ⊗≫ D ◁ (k ▷ X ≫ g) ⊗≫ ε_ X D ▷ V ⊗≫ 𝟙 _ := by rw [bendCrossing_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ D ◁ f ⊗≫ ((D ⊗ X) ◁ k ≫ ε_ X D ▷ V) ⊗≫ 𝟙 V := by rw [h]; monoidal
    _ = (bendCrossing X D U f ▷ X ≫ (α_ _ _ _).hom ≫ U ◁ ε_ X D ≫ (ρ_ U).hom) ≫ k := by
      rw [whisker_exchange, bendCrossing_evaluation]
      monoidal
    _ = 𝟙 _ ⊗≫ bendCrossing X D U f ▷ X ⊗≫ (U ◁ ε_ X D ≫ k ▷ 𝟙_ M) ⊗≫ 𝟙 V := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {mode : Bool}

/-- Crossing from the left of a block to its right in the word category. -/
def rightPass (mode : Bool) (σ : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) :
    strand mode a ⊗ (⟨s⟩ : WordBoundary C mode) ⟶ (⟨s⟩ : WordBoundary C mode) ⊗ strand mode a :=
  ofWord mode (crossRight σ a s)

/-- Crossing from the right of a block to its left in the word category. -/
def leftPass (mode : Bool) (σ : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) :
    (⟨s⟩ : WordBoundary C mode) ⊗ strand mode a ⟶ strand mode a ⊗ (⟨s⟩ : WordBoundary C mode) :=
  ofWord mode (crossLeft σ a s)

/-- The single crossing of two signed strands in the word category. -/
def swap (mode : Bool) (σ : CrossingSign) (a b : SignedColor C) :
    strand mode a ⊗ strand mode b ⟶ strand mode b ⊗ strand mode a :=
  ofWord mode (crossing σ a b)

theorem rightPass_cons (σ : CrossingSign) (a b : SignedColor C) (s : List (SignedColor C)) :
    rightPass mode σ a (b :: s) = across _ _ _ (swap mode σ a b) (rightPass mode σ a s) := by
  let f := swap mode σ a b ▷ (⟨s⟩ : WordBoundary C mode)
  let g := strand mode b ◁ rightPass mode σ a s
  change f ≫ g = 𝟙 _ ≫ f ≫ 𝟙 _ ≫ g ≫ 𝟙 _
  repeat' first | erw [Category.id_comp] | erw [Category.comp_id]

private theorem leftPass_cons (σ : CrossingSign) (a b : SignedColor C) (s : List (SignedColor C)) :
    leftPass mode σ a (b :: s) = backAcross _ _ _ (swap mode σ b a) (leftPass mode σ a s) := by
  let f := strand mode b ◁ leftPass mode σ a s
  let g := swap mode σ b a ▷ (⟨s⟩ : WordBoundary C mode)
  change f ≫ g = 𝟙 _ ≫ f ≫ 𝟙 _ ≫ g ≫ 𝟙 _
  repeat' first | erw [Category.id_comp] | erw [Category.comp_id]

theorem pass_single_up (σ : CrossingSign) (V : C) (u : SignedColor C) :
    swap mode σ (up V) u = bendCrossing (strand mode (down V)) (strand mode (up V))
      (strand mode u) (swap mode σ.reverse u (down V)) := by
  cases u <;> cases σ <;> exact ofWord_bend ..

private theorem bend_unit {M : Type*} [Category* M] [MonoidalCategory M] (X D : M) [ExactPairing X D] :
    bendCrossing X D (𝟙_ M) ((λ_ X).hom ≫ (ρ_ X).inv) = (ρ_ D).hom ≫ (λ_ D).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (D ◁ η_ X D ⊗≫ ε_ X D ▷ D) ⊗≫ 𝟙 _ := by unfold bendCrossing; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

theorem rightPass_up (σ : CrossingSign) (V : C) (s : List (SignedColor C)) :
    rightPass mode σ (up V) s = bendCrossing (strand mode (down V)) (strand mode (up V))
      (⟨s⟩ : WordBoundary C mode) (leftPass mode σ.reverse (down V) s) := by
  induction s with
  | nil =>
    let X := strand mode (down V)
    let D := strand mode (SignedColor.up V)
    have left : leftPass mode σ.reverse (down V) [] = (λ_ X).hom ≫ (ρ_ X).inv :=
      (Category.id_comp (𝟙 X)).symm
    exact (Category.id_comp (𝟙 D)).symm.trans
      ((bend_unit X D).symm.trans (congrArg (bendCrossing X D _) left.symm))
  | cons b s ih =>
    rw [rightPass_cons, leftPass_cons, pass_single_up, ih]
    exact bendCrossing_across ..

theorem swap_cancel (σ : CrossingSign) (a b : SignedColor C) :
    swap mode σ a b ≫ swap mode σ.reverse b a = 𝟙 _ := by
  apply (ofWord_eq_iff ..).mpr
  cases a <;> cases b
  · exact WordEquiv.crossing_down_down_cancel ..
  · exact WordEquiv.crossing_down_up_cancel ..
  · exact WordEquiv.crossing_up_down_cancel ..
  · exact WordEquiv.crossing_up_up_cancel ..

private theorem across_iso {M : Type*} [Category* M] [MonoidalCategory M] {X U V : M}
    (f : X ⊗ U ≅ U ⊗ X) (g : X ⊗ V ≅ V ⊗ X) :
    ∃ i : X ⊗ (U ⊗ V) ≅ (U ⊗ V) ⊗ X,
      i.hom = across X U V f.hom g.hom ∧ i.inv = backAcross X U V f.inv g.inv :=
  ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso f V ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso U g ≪≫ (α_ _ _ _).symm,
    rfl, by simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
      backAcross]⟩

theorem exists_pass_iso (σ : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) :
    ∃ i : strand mode a ⊗ (⟨s⟩ : WordBoundary C mode) ≅ (⟨s⟩ : WordBoundary C mode) ⊗ strand mode a,
      i.hom = rightPass mode σ a s ∧ i.inv = leftPass mode σ.reverse a s := by
  induction s with
  | nil => exact ⟨Iso.refl _, rfl, rfl⟩
  | cons b s ih =>
    obtain ⟨j, hj, kj⟩ := ih
    let crossingIso : strand mode a ⊗ strand mode b ≅ strand mode b ⊗ strand mode a :=
      ⟨swap mode σ a b, swap mode σ.reverse b a, swap_cancel ..,
        by cases σ <;> exact swap_cancel ..⟩
    obtain ⟨i, hi, ki⟩ := across_iso crossingIso j
    exact ⟨i, hi.trans (hj ▸ (rightPass_cons σ a b s).symm),
      ki.trans (kj ▸ (leftPass_cons σ.reverse a b s).symm)⟩

/-- The square for a strand passing across a typed word. -/
def Passes (σ : CrossingSign) (a : SignedColor C) {s t : List (SignedColor C)} (f : RibbonWord s t)
    (mode : Bool) : Prop :=
  rightPass mode σ a s ≫ ofWord mode f ▷ strand mode a = strand mode a ◁ ofWord mode f ≫ rightPass mode σ a t

/-- Bending a downward pass transports any commuting square to the upward strand. -/
theorem Passes.up {σ : CrossingSign} {s t : List (SignedColor C)} {V : C}
    {f : RibbonWord s t} (h : Passes σ (down V) f mode) : Passes σ (up V) f mode := by
  let X := strand mode (down V)
  let D := strand mode (SignedColor.up V)
  let k := ofWord mode f
  obtain ⟨i, hi, ki⟩ := exists_pass_iso (mode := mode) σ (down V) s
  obtain ⟨j, hj, kj⟩ := exists_pass_iso (mode := mode) σ (down V) t
  have nat : i.hom ≫ k ▷ X = X ◁ k ≫ j.hom := by rw [hi, hj]; exact h
  have inv : k ▷ X ≫ j.inv = i.inv ≫ X ◁ k := by
    apply (cancel_epi i.hom).mp
    rw [← Category.assoc, nat, Category.assoc, j.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [ki, kj] at inv
  unfold Passes
  rw [rightPass_up, rightPass_up]
  exact (bendCrossing_naturality _ _ k inv).symm

/-- Conjugating the downward coupon slide by the cup and cap gives the slide for
every strand direction, for either depth order and every input and output arity. -/
theorem _root_.Turaev94.WordEquiv.coupon_slide (σ : CrossingSign) (a : SignedColor C)
    {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t) :
    WordEquiv true ((crossRight σ a s).comp ((ofGenerator (.coupon f)).tensor (.id [a])))
      (((RibbonWord.id [a]).tensor (ofGenerator (.coupon f))).comp (crossRight σ a t)) := by
  cases a with
  | down V => exact .coupon rfl (.slide f σ V)
  | up V =>
    have h : Passes σ (down V) (ofGenerator (.coupon f)) true :=
      (ofWord_eq_iff ..).mpr (WordEquiv.coupon rfl (.slide f σ V))
    exact (ofWord_eq_iff ..).mp h.up

end Turaev94.WordBoundary
