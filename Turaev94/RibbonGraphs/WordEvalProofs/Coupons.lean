/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations
import Turaev94.RibbonGraphs.WordEvalProofs.Elementary

/-!
# Block crossings, full twists, and coupon moves

Induction on the crossed block identifies a sequence of crossings with the
braiding of its boundary object. Balancing then identifies a block's full
twist with its twist component, including the empty block.
-/

@[expose] public section

namespace Turaev94.WordEvalProofs

open CategoryTheory MonoidalCategory BraidedCategory TauCeti RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C]

/-- Expose the last strand as a tensor factor, removing its trailing unit. -/
private def splitLast (s : List (SignedColor C)) (a : SignedColor C) :
    boundaryObject (s ++ [a]) ≅ boundaryObject s ⊗ a.object :=
  boundaryAppendIso s [a] ≪≫ whiskerLeftIso (boundaryObject s) (ρ_ a.object)

private theorem eval_crossRight (sign : CrossingSign) (a : SignedColor C)
    (s : List (SignedColor C)) :
    evalWord (crossRight sign a s) =
      (braid sign a.object (boundaryObject s)).hom ≫ (splitLast s a).inv := by
  induction s with
  | nil =>
    dsimp only [crossRight, evalWord, boundaryObject]
    rw [@braiding_tensorUnit_right C _ _ (signedBraiding sign)]
    dsimp only [splitLast, boundaryAppendIso, boundaryObject, whiskerLeftIso, Iso.trans, Iso.symm]
    monoidal
  | cons b r ih =>
    simp only [crossRight, evalWord, eval_crossing, ih]
    dsimp only [boundaryObject]
    rw [@braiding_tensor_right_hom C _ _ (signedBraiding sign) a.object b.object (boundaryObject r)]
    dsimp only [splitLast, boundaryPairIso, boundaryAppendIso, boundaryObject, whiskerLeftIso,
      Iso.trans, Iso.symm]
    monoidal

private theorem eval_crossLeft (sign : CrossingSign) (a : SignedColor C)
    (s : List (SignedColor C)) :
    evalWord (crossLeft sign a s) =
      (splitLast s a).hom ≫ (braid sign (boundaryObject s) a.object).hom := by
  induction s with
  | nil =>
    dsimp only [crossLeft, evalWord, boundaryObject]
    rw [@braiding_tensorUnit_left C _ _ (signedBraiding sign)]
    dsimp only [splitLast, boundaryAppendIso, boundaryObject, whiskerLeftIso, Iso.trans, Iso.symm]
    monoidal
  | cons b r ih =>
    simp only [crossLeft, evalWord, eval_crossing, ih]
    dsimp only [boundaryObject]
    rw [@braiding_tensor_left_hom C _ _ (signedBraiding sign) b.object (boundaryObject r) a.object]
    dsimp only [splitLast, boundaryPairIso, boundaryAppendIso, boundaryObject, whiskerLeftIso,
      Iso.trans, Iso.symm]
    monoidal

variable [RibbonCategory C]

private theorem eval_fullTwist (sign : CrossingSign) (s : List (SignedColor C)) :
    evalWord (fullTwist sign s) = (turn sign).hom.app (boundaryObject s) := by
  induction s with
  | nil =>
    cases sign with
    | pos => exact BalancedCategory.twist_hom_app_unit.symm
    | neg => exact BalancedCategory.twist_inv_app_unit.symm
  | cons a r ih =>
    simp only [fullTwist, evalWord, eval_strandTwist, ih, eval_crossRight, eval_crossLeft,
      Category.assoc]
    erw [Category.assoc (braid sign a.object (boundaryObject r)).hom,
      Iso.inv_hom_id_assoc (splitLast r a)]
    dsimp only [boundaryObject]
    rw [turn_tensor sign a.object (boundaryObject r)]
    dsimp only [boundaryAppendIso, boundaryObject, Iso.trans, Iso.symm, whiskerLeftIso]
    simp only [tensorHom_def]
    monoidal

/-- Both coupon moves evaluate to naturality on the complete boundary objects. -/
theorem eval_coupon_relation {s t : List (SignedColor C)} {w w' : RibbonWord s t}
    (h : CouponRelation w w') : evalWord w = evalWord w' := by
  cases h with
  | @slide s t f sign V =>
    simp only [evalWord, evalGenerator, eval_crossRight]
    calc
      _ = ((braid sign V (boundaryObject s)).hom ≫ f ▷ V) ≫ (splitLast t (down V)).inv := by
        dsimp only [splitLast, Iso.trans, whiskerLeftIso, SignedColor.object]
        simp only [Category.assoc, tensorHom_id]
        erw [Category.assoc (braid sign V (boundaryObject s)).hom,
          Category.assoc (boundaryObject s ◁ (ρ_ V).inv),
          Iso.inv_hom_id_assoc (boundaryAppendIso s [down V])]
        dsimp only [boundaryObject, SignedColor.object]
        monoidal
      _ = _ := by
        rw [← @braiding_naturality_right C _ _ (signedBraiding sign) V _ _ f]
        dsimp only [boundaryAppendIso, boundaryObject, SignedColor.object, Iso.trans, Iso.symm,
          whiskerLeftIso]
        simp only [id_tensorHom]
        monoidal
  | belt f =>
    simp only [evalWord, evalGenerator, eval_fullTwist]
    change BalancedCategory.twist.inv.app _ ≫ f ≫ BalancedCategory.twist.hom.app _ = f
    rw [show f ≫ BalancedCategory.twist.hom.app _ = _ from BalancedCategory.twist.hom.naturality f,
      ← Category.assoc, Iso.inv_hom_id_app]
    simp

end Turaev94.WordEvalProofs
