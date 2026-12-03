/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations
import Turaev94.RibbonGraphs.WordEvalProofs.Coupons
import Turaev94.RibbonGraphs.WordEvalProofs.Fundamental
import Turaev94.RibbonGraphs.WordEvalProofs.Monoidal

/-!
# Independence of ribbon word evaluation

Induction on the word equivalence of I.3.5 reduces independence to the
monoidal laws, the fundamental tangle relations, and the coupon moves.
-/

@[expose] public section

namespace Turaev94.Providers.RibbonWordEvaluation

open CategoryTheory MonoidalCategory TauCeti WordEvalProofs

/-- Equivalent words have equal evaluations in any ribbon category. -/
public theorem result {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
    {s t : List (SignedColor C)} {f g : RibbonWord s t} (h : WordEquiv true f g) :
    evalWord f = evalWord g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | comp _ _ ih ik => simp only [evalWord, ih, ik]
  | tensor _ _ ih ik => simp only [evalWord, ih, ik]
  | idComp => exact Category.id_comp _
  | compId => exact Category.comp_id _
  | assoc => exact Category.assoc _ _ _
  | tensorId => simp only [evalWord, id_tensorHom_id, Category.id_comp, Iso.hom_inv_id]
  | interchange =>
    simp only [evalWord, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc]
  | tensorAssoc => apply eval_tensor_assoc
  | tensorUnitLeft f =>
    dsimp only [evalWord, boundaryAppendIso, Iso.symm, boundaryObject]
    simp only [id_tensorHom]
    monoidal
  | tensorUnitRight => apply eval_tensor_unit_right
  | tangle h => exact eval_fundamental_relation h
  | coupon _ h => exact eval_coupon_relation h

end Turaev94.Providers.RibbonWordEvaluation
