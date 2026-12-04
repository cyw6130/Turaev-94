/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.OrientedTriples
public import Turaev94.RibbonGraphs.Projection

/-!
# Passing a strand across elementary features

Sliding an evaluation or coevaluation through a crossing straightens one
bent strand. These identities and the oriented braid relation give naturality
of a block crossing under the moves of I.4.6.
-/

@[expose] public section

namespace Turaev94.WordBoundary

open CategoryTheory MonoidalCategory ExactPairing RibbonWord SignedColor

section
variable {M : Type*} [Category* M] [MonoidalCategory M]

private theorem across_assoc {X U V W : M} (f : X ⊗ U ⟶ U ⊗ X) (g : X ⊗ V ⟶ V ⊗ X)
    (h : X ⊗ W ⟶ W ⊗ X) :
    across X U (V ⊗ W) f (across X V W g h) =
      X ◁ (α_ U V W).inv ≫ across X (U ⊗ V) W (across X U V f g) h ≫ (α_ U V W).hom ▷ X := by
  unfold across
  monoidal

private theorem across_unit {X U : M} (f : X ⊗ U ⟶ U ⊗ X) :
    across X (𝟙_ M) U ((ρ_ X).hom ≫ (λ_ X).inv) f =
      X ◁ (λ_ U).hom ≫ f ≫ (λ_ U).inv ▷ X := by unfold across; monoidal

private theorem across_naturality {X U V U' V' : M}
    {f : X ⊗ U ⟶ U ⊗ X} {g : X ⊗ V ⟶ V ⊗ X}
    {f' : X ⊗ U' ⟶ U' ⊗ X} {g' : X ⊗ V' ⟶ V' ⊗ X}
    (h : U ⟶ U') (k : V ⟶ V') (hf : f ≫ h ▷ X = X ◁ h ≫ f') (hg : g ≫ k ▷ X = X ◁ k ≫ g') :
    across X U V f g ≫ (h ⊗ₘ k) ▷ X = X ◁ (h ⊗ₘ k) ≫ across X U' V' f' g' := by
  unfold across
  calc
    _ = 𝟙 _ ⊗≫ f ▷ V ⊗≫ U ◁ (g ≫ k ▷ X) ⊗≫ h ▷ (V' ⊗ X) ⊗≫ 𝟙 _ := by
      rw [tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ V ≫ (U ⊗ X) ◁ k) ⊗≫ (U ◁ g' ≫ h ▷ (V' ⊗ X)) ⊗≫ 𝟙 _ := by
      rw [hg]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ U) ◁ k ⊗≫ (f ≫ h ▷ X) ▷ V' ⊗≫ U' ◁ g' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange (f := h)]; monoidal
    _ = _ := by rw [hf, tensorHom_def']; monoidal

/-- Passing a positive cup across the bent strand and its original strand, before
cancelling the inverse crossing. -/
theorem coevaluation_bendCrossing {X D U : M} [ExactPairing X D] (f : U ⊗ X ⟶ X ⊗ U) :
    η_ X D ▷ U ≫ (α_ X D U).hom ≫ X ◁ bendCrossing X D U f =
      (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ η_ X D ≫ (α_ U X D).inv ≫ f ▷ D ≫ (α_ X U D).hom := by
  unfold bendCrossing
  calc
    _ = 𝟙 _ ⊗≫ (η_ X D ▷ (U ⊗ 𝟙_ M) ≫ (X ⊗ D) ◁ U ◁ η_ X D) ⊗≫
        X ◁ D ◁ f ▷ D ⊗≫ X ◁ ε_ X D ▷ U ▷ D ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ U ◁ η_ X D ⊗≫ (η_ X D ▷ ((U ⊗ X) ⊗ D) ≫ (X ⊗ D) ◁ f ▷ D) ⊗≫
        X ◁ ε_ X D ▷ U ▷ D ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ η_ X D ⊗≫ f ▷ D ⊗≫
        (η_ X D ▷ X ⊗≫ X ◁ ε_ X D) ▷ U ▷ D ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

end

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] {mode : Bool}

/-- Crossing an appended list is crossing its two blocks consecutively. -/
theorem rightPass_append (σ : CrossingSign) (a : SignedColor C) (s t : List (SignedColor C)) :
    rightPass mode σ a (s ++ t) = across _ _ _ (rightPass mode σ a s) (rightPass mode σ a t) := by
  let X := strand mode a
  induction s with
  | nil =>
    have emp : rightPass mode σ a [] = (ρ_ X).hom ≫ (λ_ X).inv := (Category.id_comp (𝟙 X)).symm
    rw [emp]
    refine Eq.trans ?_ (across_unit (X := X) (U := ⟨t⟩) (rightPass mode σ a t)).symm
    change _ = X ◁ 𝟙 _ ≫ _ ≫ 𝟙 _ ▷ X
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, List.nil_append]
  | cons b s ih =>
    simp only [List.cons_append, rightPass_cons, ih]
    refine (across_assoc (swap mode σ a b) (rightPass mode σ a s) (rightPass mode σ a t)).trans ?_
    change _ ◁ 𝟙 _ ≫ _ ≫ 𝟙 _ ▷ _ = _
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp]
    exact Category.comp_id _

theorem rightPass_singleton (σ : CrossingSign) (a b : SignedColor C) :
    rightPass mode σ a [b] = swap mode σ a b :=
  (ofWord_eq_iff ..).mpr (((WordEquiv.tensorUnitRight (crossing σ a b)).comp (.tensorId [b] [a])).trans (.compId _))

theorem Passes.tensor {σ : CrossingSign} {a : SignedColor C} {s t u v : List (SignedColor C)}
    {f : RibbonWord s t} {g : RibbonWord u v} (h : Passes σ a f mode) (k : Passes σ a g mode) :
    Passes σ a (f.tensor g) mode := by
  unfold Passes
  rw [rightPass_append, rightPass_append]
  exact across_naturality _ _ h k

theorem Passes.comp {σ : CrossingSign} {a : SignedColor C} {s t u : List (SignedColor C)}
    {f : RibbonWord s t} {g : RibbonWord t u} (h : Passes σ a f mode) (k : Passes σ a g mode) :
    Passes σ a (f.comp g) mode := by
  let A := strand mode a
  change _ ≫ (ofWord mode f ≫ ofWord mode g) ▷ A = A ◁ (ofWord mode f ≫ ofWord mode g) ≫ _
  rw [comp_whiskerRight, whiskerLeft_comp, ← Category.assoc, h, Category.assoc, k, Category.assoc]

theorem passes_id (σ : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) :
    Passes σ a (.id s) mode := by
  change _ ≫ 𝟙 _ ▷ _ = _ ◁ 𝟙 _ ≫ _
  rw [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]

theorem passes_crossing (σ τ : CrossingSign) (a b c : SignedColor C) :
    Passes σ a (crossing τ b c) mode := by
  unfold Passes
  rw [rightPass_cons σ a b [c], rightPass_cons σ a c [b], rightPass_singleton, rightPass_singleton]
  exact rightPass_crossing σ τ a b c

theorem rightPass_pair (σ : CrossingSign) (a b c : SignedColor C) :
    rightPass mode σ a [b,c] =
      swap mode σ a b ▷ strand mode c ≫ strand mode b ◁ swap mode σ a c := by
  rw [rightPass_cons, rightPass_singleton]
  change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  repeat' first | erw [Category.id_comp] | erw [Category.comp_id]
  rfl

theorem passes_cup (σ : CrossingSign) (a : SignedColor C) (V : C) :
    Passes σ a (cup V) mode := by
  let U := strand mode a
  let X := strand mode (down V)
  let D := strand mode (up V)
  let f := swap mode σ a (down V)
  let g : U ⊗ D ≅ D ⊗ U :=
    ⟨swap mode σ a (up V), swap mode σ.reverse (up V) a, swap_cancel .., by cases σ <;> exact swap_cancel ..⟩
  have hg : g.inv = bendCrossing X D U f := by cases σ <;> exact pass_single_up ..
  have h := coevaluation_bendCrossing (D := D) f
  rw [← hg] at h
  change η_ X D ▷ U ≫ 𝟙 _ ≫ X ◁ g.inv =
    𝟙 _ ≫ 𝟙 _ ≫ U ◁ η_ X D ≫ 𝟙 _ ≫ f ▷ D ≫ 𝟙 _ at h
  repeat' first | erw [Category.id_comp] at h | erw [Category.comp_id] at h
  unfold Passes
  rw [rightPass_pair]
  change 𝟙 _ ≫ η_ X D ▷ U = U ◁ η_ X D ≫ f ▷ D ≫ X ◁ g.hom
  erw [Category.id_comp, ← Category.assoc, ← h, Category.assoc, ← whiskerLeft_comp, g.inv_hom_id, whiskerLeft_id, Category.comp_id]

theorem passes_cap (σ : CrossingSign) (a : SignedColor C) (V : C) :
    Passes σ a (cap V) mode := by
  let U := strand mode a
  let X := strand mode (down V)
  let D := strand mode (up V)
  let f := swap mode σ a (down V)
  let g : U ⊗ D ≅ D ⊗ U :=
    ⟨swap mode σ a (up V), swap mode σ.reverse (up V) a, swap_cancel .., by cases σ <;> exact swap_cancel ..⟩
  have hg : g.inv = bendCrossing X D U f := by cases σ <;> exact pass_single_up ..
  have h := bendCrossing_evaluation (D := D) f
  rw [← hg] at h
  change g.inv ▷ X ≫ 𝟙 _ ≫ U ◁ ε_ X D ≫ 𝟙 _ = 𝟙 _ ≫ D ◁ f ≫ 𝟙 _ ≫ ε_ X D ▷ U ≫ 𝟙 _ at h
  repeat' first | erw [Category.id_comp] at h | erw [Category.comp_id] at h
  unfold Passes
  rw [rightPass_pair]
  change (g.hom ▷ X ≫ D ◁ f) ≫ ε_ X D ▷ U = U ◁ ε_ X D ≫ 𝟙 _
  erw [Category.comp_id, Category.assoc, ← h, ← Category.assoc, ← comp_whiskerRight, g.hom_inv_id, id_whiskerRight, Category.id_comp]
  rfl

private theorem passes_twist_pos (σ : CrossingSign) (a : SignedColor C) (V : C) :
    Passes σ a (twist .pos V) mode := by
  have h (W : C) : Passes σ (down W) (twist .pos V) mode := by
    unfold Passes
    rw [rightPass_singleton]
    exact ((ofWord_eq_iff ..).mpr (WordEquiv.tangle (.slideTwist σ W V))).symm
  cases a with
  | down W => exact h W
  | up W => exact (h W).up

theorem passes_twist (σ τ : CrossingSign) (a : SignedColor C) (V : C) :
    Passes σ a (twist τ V) mode := by
  cases τ with
  | pos => exact passes_twist_pos σ a V
  | neg =>
    let X := strand mode a
    let θ : strand mode (down V) ≅ strand mode (down V) :=
      ⟨ofWord mode (twist .pos V), ofWord mode (twist .neg V),
        (ofWord_eq_iff ..).mpr (.tangle (.twistPosNeg V)), (ofWord_eq_iff ..).mpr (.tangle (.twistNegPos V))⟩
    let i : X ⊗ strand mode (down V) ⟶ strand mode (down V) ⊗ X := rightPass mode σ a [down V]
    have h : i ≫ θ.hom ▷ X = X ◁ θ.hom ≫ i := passes_twist_pos σ a V
    change i ≫ θ.inv ▷ X = X ◁ θ.inv ≫ i
    apply (cancel_mono (whiskerRightIso θ X).hom).mp
    change (i ≫ θ.inv ▷ X) ≫ θ.hom ▷ X = (X ◁ θ.inv ≫ i) ≫ θ.hom ▷ X
    rw [Category.assoc, ← comp_whiskerRight, θ.inv_hom_id, id_whiskerRight, Category.comp_id,
      Category.assoc, h, ← Category.assoc, ← whiskerLeft_comp, θ.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- The strand pass commutes with every word allowed by the coupon flag. -/
theorem passes_word (σ : CrossingSign) (a : SignedColor C) {s t : List (SignedColor C)}
    (w : RibbonWord s t) (hw : w.CouponFree ∨ mode = true) : Passes σ a w mode := by
  induction w with
  | id s => exact passes_id σ a s
  | ofGenerator g =>
    cases g with
    | x τ V W => exact passes_crossing σ τ a (down V) (down W)
    | z τ V W =>
      cases τ with
      | pos => exact passes_crossing σ .neg a (down V) (up W)
      | neg => exact passes_crossing σ .pos a (down V) (up W)
    | twist τ V => exact passes_twist σ τ a V
    | cup V => exact passes_cup σ a V
    | cap V => exact passes_cap σ a V
    | coupon f =>
      obtain h | rfl := hw
      · exact False.elim h
      · exact (ofWord_eq_iff ..).mpr (WordEquiv.coupon_slide σ a f)
  | comp f g ih jh =>
    exact (ih (hw.imp_left And.left)).comp (jh (hw.imp_left And.right))
  | tensor f g ih jh =>
    exact (ih (hw.imp_left And.left)).tensor (jh (hw.imp_left And.right))

/-- The inverse block crossing transports a naturality square in the other direction. -/
theorem Passes.leftPass_naturality {σ : CrossingSign} {a : SignedColor C} {s t : List (SignedColor C)}
    {w : RibbonWord s t} (h : Passes σ a w mode) :
    ofWord mode w ▷ strand mode a ≫ leftPass mode σ.reverse a t =
      leftPass mode σ.reverse a s ≫ strand mode a ◁ ofWord mode w := by
  obtain ⟨i, hi, ki⟩ := exists_pass_iso (mode := mode) σ a s
  obtain ⟨j, hj, kj⟩ := exists_pass_iso (mode := mode) σ a t
  unfold Passes at h
  rw [← hi, ← hj] at h
  rw [← ki, ← kj]
  apply (cancel_epi i.hom).mp
  rw [← Category.assoc, h, Category.assoc, j.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

theorem leftPass_singleton (σ : CrossingSign) (a b : SignedColor C) :
    leftPass mode σ a [b] = swap mode σ b a := by
  apply (ofWord_eq_iff ..).mpr
  exact ((WordEquiv.tensorId [b] [a]).comp (WordEquiv.tensorUnitRight (crossing σ b a))).trans (.idComp _)

/-- The word on either side of a strand passing over or under a feature.
This includes both opposite extrema, with all strand orientations. -/
theorem _root_.Turaev94.WordEquiv.crossRight_naturality (σ : CrossingSign) (a : SignedColor C)
    {s t : List (SignedColor C)} (w : RibbonWord s t) (hw : w.CouponFree ∨ mode = true) :
    WordEquiv mode ((crossRight σ a s).comp (w.tensor (.id [a])))
      (((RibbonWord.id [a]).tensor w).comp (crossRight σ a t)) :=
  (ofWord_eq_iff ..).mp (passes_word σ a w hw)

end Turaev94.WordBoundary
