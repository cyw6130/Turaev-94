/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.TraceClosure
import TauCeti.CategoryTheory.Monoidal.Pivotal.OfBalanced
import TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld

/-!
# Reversing the orientation at cups and caps

The positive and negative bends are the two pivotal pairings. An isomorphism
from the new color to the old right dual transports each bend to the opposite
one. The double-dual comparison is the pivotal isomorphism induced by the twist.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory ExactPairing TauCeti RibbonWord SignedColor
open scoped CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]

attribute [local instance] pivotalOfBalanced

/-- The change of the downward strand object when its core is reversed. -/
noncomputable def reverseDownIso {X Y : C} (e : Y ≅ Xᘁ) : X ≅ Yᘁ :=
  pivotalIsoApp X ≪≫ e.rightAdjointMate

omit [RibbonCategory C] in
private theorem down_mate {X Y : C} (e : Y ≅ Xᘁ) :
    ((reverseDownIso e).inv)ᘁ = e.inv ≫ (pivotalIsoApp Y).hom := by
  simp only [reverseDownIso, Iso.trans_inv, Iso.rightAdjointMate_inv]
  rw [comp_rightAdjointMate,← pivotalIsoApp_rightDual,pivotalIsoApp_hom_naturality]

omit [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] in
private theorem cup_iso {X Y : C} (e : X ≅ Y) :
    η_ X Xᘁ ≫ (e.hom ⊗ₘ e.invᘁ) = η_ Y Yᘁ := by
  rw [tensorHom_def',← Category.assoc,coevaluation_comp_rightAdjointMate,Category.assoc,
    ← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,Category.comp_id]

omit [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] in
private theorem cap_iso {X Y : C} (e : X ≅ Y) :
    (e.invᘁ ⊗ₘ e.hom) ≫ ε_ Y Yᘁ = ε_ X Xᘁ := by
  rw [tensorHom_def,Category.assoc,← rightAdjointMate_comp_evaluation,← comp_whiskerRight_assoc,
    ← comp_rightAdjointMate,Iso.hom_inv_id,rightAdjointMate_id,id_whiskerRight,Category.id_comp]

/-- Coevaluation with the two strand directions interchanged. -/
noncomputable def pivotalCup (X : C) : 𝟙_ C ⟶ Xᘁ ⊗ X :=
  η_ Xᘁ Xᘁᘁ ≫ Xᘁ ◁ (pivotalIsoApp X).inv

/-- Evaluation with the two strand directions interchanged. -/
noncomputable def pivotalCap (X : C) : X ⊗ Xᘁ ⟶ 𝟙_ C :=
  (pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ Xᘁ Xᘁᘁ

omit [RibbonCategory C] in
/-- The negative cup reads the pivotal coevaluation. -/
theorem eval_pivotalCup (X : C) :
    evalWord (cupNeg X) = pivotalCup X ≫ (boundaryPairIso (up X) (down X)).inv := by
  unfold pivotalCup
  rw [pivotalOfBalanced_pivotalIsoApp_inv,whiskerLeft_comp,← Category.assoc,coevaluation_comp_drinfeldIso_inv]
  dsimp only [cupNeg,evalWord,evalGenerator,boundaryPairIso,boundaryAppendIso,boundaryObject,SignedColor.object,
    List.cons_append,List.nil_append,whiskerLeftIso,Iso.trans,Iso.symm]
  monoidal

omit [RibbonCategory C] in
/-- The negative cap reads the pivotal evaluation. -/
theorem eval_pivotalCap (X : C) :
    evalWord (capNeg X) = (boundaryPairIso (down X) (up X)).hom ≫ pivotalCap X := by
  have hc : pivotalCap X = BalancedCategory.twist.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
    unfold pivotalCap
    rw [pivotalOfBalanced_pivotalIsoApp_hom, comp_whiskerRight, Category.assoc]
    exact congrArg (BalancedCategory.twist.hom.app X ▷ Xᘁ ≫ ·) (drinfeldIso_hom_comp_evaluation X)
  rw [hc]
  dsimp only [capNeg,evalWord,evalGenerator,boundaryPairIso,boundaryAppendIso,boundaryObject,SignedColor.object,
    List.cons_append,List.nil_append,whiskerLeftIso,Iso.trans,Iso.symm]
  monoidal

omit [RibbonCategory C] in
/-- Transporting the positive cup across a reversal gives the negative cup. -/
theorem coevaluation_comp_reverseDownIso {X Y : C} (e : Y ≅ Xᘁ) :
    η_ X Xᘁ ≫ ((reverseDownIso e).hom ⊗ₘ e.inv) = pivotalCup Y := by
  have h := cup_iso (reverseDownIso e)
  rw [down_mate] at h
  rw [← cancel_mono (Yᘁ ◁ (pivotalIsoApp Y).hom)]
  simpa only [pivotalCup, tensorHom_def, whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom, Category.comp_id] using h

omit [RibbonCategory C] in
/-- Transporting the negative cup across a reversal gives the positive cup. -/
theorem pivotalCup_comp_reverseDownIso {X Y : C} (e : Y ≅ Xᘁ) :
    pivotalCup X ≫ (e.inv ⊗ₘ (reverseDownIso e).hom) = η_ Y Yᘁ := by
  simp only [reverseDownIso, Iso.trans_hom, Iso.rightAdjointMate_hom]
  change (η_ Xᘁ Xᘁᘁ ≫ Xᘁ ◁ (pivotalIsoApp X).inv) ≫
    (e.inv ⊗ₘ ((pivotalIsoApp X).hom ≫ e.homᘁ)) = _
  rw [tensorHom_def',Category.assoc,← whiskerLeft_comp_assoc,Iso.inv_hom_id_assoc]
  simpa only [tensorHom_def', Category.assoc, Iso.symm_hom, Iso.symm_inv] using cup_iso e.symm

omit [RibbonCategory C] in
/-- Transport of the negative cap recovers the positive cap. -/
theorem reverseDownIso_comp_pivotalCap {X Y : C} (e : Y ≅ Xᘁ) :
    (e.inv ⊗ₘ (reverseDownIso e).hom) ≫ pivotalCap Y = ε_ X Xᘁ := by
  have h := cap_iso (reverseDownIso e)
  rw [down_mate] at h
  simpa only [pivotalCap,tensorHom_def',comp_whiskerRight,Category.assoc] using h

omit [RibbonCategory C] in
/-- Transport of the positive cap recovers the negative cap. -/
theorem reverseDownIso_comp_evaluation {X Y : C} (e : Y ≅ Xᘁ) :
    ((reverseDownIso e).hom ⊗ₘ e.inv) ≫ ε_ Y Yᘁ = pivotalCap X := by
  simp only [reverseDownIso, Iso.trans_hom, Iso.rightAdjointMate_hom]
  rw [tensorHom_def,Category.assoc,comp_whiskerRight,Category.assoc]
  simpa only [pivotalCap, tensorHom_def, Category.assoc, Iso.symm_hom, Iso.symm_inv] using
    congrArg ((pivotalIsoApp X).hom ▷ Xᘁ ≫ ·) (cap_iso e.symm)

end Turaev94.KirbyCalculus
