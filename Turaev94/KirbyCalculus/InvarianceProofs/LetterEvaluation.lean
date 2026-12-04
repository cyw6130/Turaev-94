/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.MarkedCoupon

/-!
# Evaluation of the two readings of a marked letter

The object changes on a cut intertwine the two actual readings of crossings,
bends and coupons. This is the local ribbon-category identity used to reverse
any collection of closed components.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.MarkedLetter

open CategoryTheory MonoidalCategory ExactPairing RibbonGraphs StandardProjection SignedColor
  RibbonWord AnnularInterpretation TauCeti
open scoped StrandMark

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G : ColoredRibbonSurface C [] []} (z : ∀ a, StrandDuality (G.annulusColor a))

/-- The lower cut of a letter keeps its order under interpretation. -/
theorem bottom_read (e : MarkedLetter G) :
    (e.interpretedWord z).1 = e.markedWord.1.map (read z) := by
  cases e with
  | cross => rfl
  | bend cup pos a =>
    cases cup <;> cases pos <;> cases hz : annularStrandDuality z a <;>
      simp [interpretedWord, markedWord, bendWord, AnnularInterpretation.read, StrandDuality.read,
        hz, StrandDuality.color, StrandDuality.reversed, StrandDuality.upColor, StrandDuality.downColor]
  | coupon q => exact (map_read_couponBoundary z q .bottom).symm

/-- The upper cut of a letter keeps its order under interpretation. -/
theorem top_read (e : MarkedLetter G) :
    (e.interpretedWord z).2.1 = e.markedWord.2.1.map (read z) := by
  cases e with
  | cross => rfl
  | bend cup pos a =>
    cases cup <;> cases pos <;> cases hz : annularStrandDuality z a <;>
      simp [interpretedWord, markedWord, bendWord, AnnularInterpretation.read, StrandDuality.read,
        hz, StrandDuality.color, StrandDuality.reversed, StrandDuality.upColor, StrandDuality.downColor] <;> rw [hz] <;> rfl
  | coupon q => exact (map_read_couponBoundary z q .top).symm

variable [BraidedCategory C] [BalancedCategory C]

omit [BraidedCategory C] [BalancedCategory C] in
private theorem pair_hom {M : Type*} {f g : M → SignedColor C} (e : ∀ i, (f i).object ≅ (g i).object)
    (a b : M) : (cutIso e [a,b]).hom = (boundaryPairIso (f a) (f b)).hom ≫
    ((e a).hom ⊗ₘ (e b).hom) ≫ (boundaryPairIso (g a) (g b)).inv := by
  rw [← cancel_mono (boundaryPairIso (g a) (g b)).hom, cutIso_pair_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private def bendCut : Bool → Bool → List Bool
  | true, true => [true,false]
  | true, false => [false,true]
  | false, _ => []

private def bendColor {X : C} (d : StrandDuality X) : Bool → SignedColor C
  | true => d.downColor
  | false => d.upColor

private noncomputable def bendIso {X : C} (d : StrandDuality X) :
    (k : Bool) → (bendColor (.keep : StrandDuality X) k).object ≅ (bendColor d k).object
  | true => d.downIso
  | false => d.upIso

omit [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [BalancedCategory C] in
private theorem cup_square {J S T U V : C} (s : S ≅ U) (t : T ≅ V) {w : J ⟶ S} {v : J ⟶ T}
    {a : J ⟶ U} {b : J ⟶ V} {u : U ⟶ V} (hw : w = a ≫ s.inv) (hv : v = b ≫ t.inv) (h : a ≫ u = b) :
    w ≫ s.hom ≫ u ≫ t.inv = 𝟙 J ≫ v := by
  rw [hw, hv, Category.id_comp, Category.assoc, s.inv_hom_id_assoc, ← Category.assoc, h]

omit [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [BalancedCategory C] in
private theorem cap_square {J S T U V : C} (s : S ≅ U) (t : T ≅ V) {w : S ⟶ J} {v : T ⟶ J}
    {a : U ⟶ J} {b : V ⟶ J} {u : U ⟶ V} (hw : w = s.hom ≫ a) (hv : v = t.hom ≫ b) (h : u ≫ b = a) :
    w ≫ 𝟙 J = (s.hom ≫ u ≫ t.inv) ≫ v := by
  rw [hw, hv, Category.comp_id, Category.assoc, Category.assoc, t.inv_hom_id_assoc, h]

omit [RigidCategory C] [BraidedCategory C] [BalancedCategory C] in
private theorem cup_same {X Y J S : C} (w : J ⟶ S) (s : S ≅ X ⊗ Y) :
    w ≫ s.hom ≫ (𝟙 X ⊗ₘ 𝟙 Y) ≫ s.inv = 𝟙 J ≫ w := by simp

omit [RigidCategory C] [BraidedCategory C] [BalancedCategory C] in
private theorem cap_same {X Y J S : C} (w : S ⟶ J) (s : S ≅ X ⊗ Y) :
    w ≫ 𝟙 J = (s.hom ≫ (𝟙 X ⊗ₘ 𝟙 Y) ≫ s.inv) ≫ w := by simp

private theorem bend_square {X : C} (d : StrandDuality X) (cup pos : Bool) :
    let s := bendCut (!cup) (!pos)
    let t := bendCut cup pos
    let f := bendColor (.keep : StrandDuality X)
    let g := bendColor d
    let w := bendWord C cup pos X
    let v := bendWord C cup (pos ^^ d.reversed) d.color
    ∀ hs ht hs' ht', w.onCut (s := s) (t := t) f hs ht ≫ (cutIso (bendIso d) t).hom =
      (cutIso (bendIso d) s).hom ≫ v.onCut g hs' ht' := by
  cases d <;> cases cup <;> cases pos <;> dsimp only <;> intro hs ht hs' ht'
  all_goals change (𝟙 _ ≫ evalWord _ ≫ 𝟙 _) ≫ _ = _ ≫ 𝟙 _ ≫ evalWord _ ≫ 𝟙 _
  all_goals simp only [Category.id_comp, Category.comp_id]
  all_goals dsimp only [Bool.not, bendCut, bendWord, StrandDuality.reversed, StrandDuality.color, Bool.xor_false, Bool.xor_true]
  all_goals rw [pair_hom]
  case keep.false.false => exact cap_same _ _
  case keep.false.true => exact cap_same _ _
  case keep.true.false => exact cup_same _ _
  case keep.true.true => exact cup_same _ _
  case reverse.false.false Y e =>
    exact cap_square _ _ (eval_pivotalCap X) rfl (reverseDownIso_comp_evaluation e)
  case reverse.false.true Y e =>
    exact cap_square _ _ rfl (eval_pivotalCap Y) (reverseDownIso_comp_pivotalCap e)
  case reverse.true.false Y e =>
    exact cup_square _ _ (eval_pivotalCup X) rfl (pivotalCup_comp_reverseDownIso e)
  case reverse.true.true Y e =>
    exact cup_square _ _ rfl (eval_pivotalCup Y) (coevaluation_comp_reverseDownIso e)

private theorem eval_bend (cup pos : Bool) (a : StrandMark G.surface.Strand) :
    let e := MarkedLetter.bend (G := G) cup pos a
    (e.interpretedWord (unchanged G)).onCut _ (bottom_read _ e) (top_read _ e) ≫
        (cutIso (strandIso z) e.markedWord.2.1).hom =
      (cutIso (strandIso z) e.markedWord.1).hom ≫
        (e.interpretedWord z).onCut _ (bottom_read _ e) (top_read _ e) := by
  rcases a with ⟨_ | (b | a)⟩ <;> cases cup <;> cases pos <;>
    first | apply bend_square (z a) | apply bend_square (StrandDuality.keep (X := G.bandColor b)) |
      apply bend_square (StrandDuality.keep (X := 𝟙_ C))
  all_goals first | rfl | (dsimp only [annularStrandDuality, unchanged, StrandDuality.reversed]; cases z a <;> rfl)

/-- The local square for every letter, on its interpreted upper and lower cut. -/
theorem eval_interpretedWord (e : MarkedLetter G) :
    (e.interpretedWord (unchanged G)).onCut _ (bottom_read _ e) (top_read _ e) ≫
        (cutIso (strandIso z) e.markedWord.2.1).hom =
      (cutIso (strandIso z) e.markedWord.1).hom ≫
        (e.interpretedWord z).onCut _ (bottom_read _ e) (top_read _ e) := by
  cases e with
  | cross sign a b =>
    dsimp only [markedWord, interpretedWord, WordReading.onCut, List.map_cons, List.map_nil]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eval_crossing_cutIso (strandIso z) sign a b
  | bend cup pos a => exact eval_bend z cup pos a
  | coupon q =>
    have fixed (side : Base) := (map_read_couponBoundary (unchanged G) q side).trans (map_read_couponBoundary z q side).symm
    dsimp only [markedWord, interpretedWord, WordReading.onCut]
    rw [cutIso_band _ _ (isBandMark_mem_couponBoundary q .top) (fixed .top),
      cutIso_band _ _ (isBandMark_mem_couponBoundary q .bottom) (fixed .bottom)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Turaev94.KirbyCalculus.MarkedLetter
