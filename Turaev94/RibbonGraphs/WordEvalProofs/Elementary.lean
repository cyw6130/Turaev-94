/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.WordEvalProofs.Signed
import Turaev94.RibbonGraphs.WordEvalProofs.Duality

/-!
# Evaluation on individual strands

Bending a crossing gives the opposite crossing on the dual object. Bending a
single twist gives its right adjoint mate, which the ribbon axiom identifies
with the twist of the dual.
-/

@[expose] public section

namespace Turaev94.WordEvalProofs

open CategoryTheory MonoidalCategory ExactPairing TauCeti RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C]

private theorem eval_bent (a : SignedColor C) (V : C)
    (w : RibbonWord [a, down V] [down V, a]) (f : a.object ⊗ V ⟶ V ⊗ a.object)
    (hw : evalWord w = (boundaryPairIso a (down V)).hom ≫ f ≫
      (boundaryPairIso (down V) a).inv) :
    evalWord (((RibbonWord.id [up V, a]).tensor (cup V)).comp <|
      (((RibbonWord.id [up V]).tensor w).tensor (RibbonWord.id [up V])).comp <|
      (cap V).tensor (RibbonWord.id [a, up V])) =
        (boundaryPairIso (up V) a).hom ≫ bentCrossing V Vᘁ a.object f ≫
          (boundaryPairIso a (up V)).inv := by
  dsimp only [evalWord]
  rw [hw]
  unfold bentCrossing
  dsimp only [evalWord, evalGenerator, boundaryPairIso, boundaryAppendIso, boundaryObject,
    SignedColor.object, List.cons_append, List.nil_append, whiskerLeftIso, Iso.trans, Iso.symm]
  monoidal

/-- The mixed crossing of I.(3.1.b) is the inverse signed braiding with the dual. -/
theorem eval_y (sign : CrossingSign) (V W : C) :
    evalWord (y sign V W) = (boundaryPairIso (up V) (down W)).hom ≫
      (braid sign W Vᘁ).inv ≫ (boundaryPairIso (down W) (up V)).inv := by
  unfold y
  rw [eval_bent (down W) V _ (braid sign W V).hom (by cases sign <;> rfl)]
  cases sign with
  | pos => exact _ ≫= bentCrossing_hom V Vᘁ W =≫ _
  | neg => exact _ ≫= bentCrossing_inv V Vᘁ W =≫ _

private theorem eval_t (sign : CrossingSign) (V W : C) :
    evalWord (t sign V W) = (boundaryPairIso (up V) (up W)).hom ≫
      (braid sign Vᘁ Wᘁ).hom ≫ (boundaryPairIso (up W) (up V)).inv := by
  unfold t
  rw [eval_bent (up W) V _ (braid sign V Wᘁ).inv (eval_y sign W V)]
  change _ ≫ bentCrossing V Vᘁ Wᘁ _ ≫ _ = _
  cases sign with
  | pos => exact _ ≫= bentCrossing_inv V Vᘁ Wᘁ =≫ _
  | neg => exact _ ≫= bentCrossing_hom V Vᘁ Wᘁ =≫ _

/-- The four choices of strand directions all give the signed braiding of their objects. -/
theorem eval_crossing (sign : CrossingSign) (a b : SignedColor C) :
    evalWord (crossing sign a b) = (boundaryPairIso a b).hom ≫
      (braid sign a.object b.object).hom ≫ (boundaryPairIso b a).inv := by
  cases a <;> cases b <;> cases sign <;> first | rfl | apply eval_t | apply eval_y

variable [RibbonCategory C]

/-- The twist on either strand direction evaluates to the corresponding twist component. -/
theorem eval_strandTwist (sign : CrossingSign) (a : SignedColor C) :
    evalWord (strandTwist sign a) =
      (ρ_ a.object).hom ≫ (turn sign).hom.app a.object ≫ (ρ_ a.object).inv := by
  cases a with
  | down V => cases sign <;> rfl
  | up V =>
    cases sign <;> dsimp only [strandTwist, evalWord, evalGenerator, boundaryPairIso,
      boundaryAppendIso, boundaryObject, SignedColor.object, List.cons_append, List.nil_append,
      whiskerLeftIso, Iso.trans, Iso.symm]
    · rw [RibbonCategory.twist_rightDual]
      unfold rightAdjointMate
      monoidal
    · change _ = (ρ_ Vᘁ).hom ≫ BalancedCategory.twist.inv.app Vᘁ ≫ (ρ_ Vᘁ).inv
      rw [RibbonCategory.twist_inv_rightDual]
      unfold rightAdjointMate
      monoidal

end Turaev94.WordEvalProofs
