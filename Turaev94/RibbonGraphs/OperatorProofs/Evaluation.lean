/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Category
import Turaev94.RibbonGraphs.WordEvalProofs.Coupons
import Turaev94.RibbonGraphs.WordEvalProofs.Fundamental
import Turaev94.RibbonGraphs.WordEvalProofs.Monoidal

/-!
# Independence of ribbon word evaluation

Induction on the word equivalence of I.3.5 reduces independence to the
monoidal laws, the fundamental tangle relations, and the coupon moves.
-/

@[expose] public section

namespace Turaev94.OperatorProofs

open CategoryTheory MonoidalCategory TauCeti WordEvalProofs

/-- Equivalent words have equal evaluations in any ribbon category. -/
private theorem evalWord_congr {C : Type*} [Category* C] [MonoidalCategory C]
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

universe u v

/-- Interpretation of the generating words as arrows of the geometric category, with
the generators and relations of I.3. Composition is read from bottom to top. -/
structure PresentedArrows (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [cat : Category.{max u v} (RibbonGraphCat C)] where
  arrow {s t : RibbonGraphCat C} : RibbonWord s t → cat.toQuiver.Hom s t
  surjective {s t} : Function.Surjective (arrow (s := s) (t := t))
  eq_iff {s t : RibbonGraphCat C} (f g : RibbonWord s t) : arrow f = arrow g ↔ WordEquiv true f g
  id (s : RibbonGraphCat C) : arrow (.id s) = 𝟙 s
  comp {r s t : RibbonGraphCat C} (f : RibbonWord r s) (h : RibbonWord s t) :
    arrow (f.comp h) = arrow f ≫ arrow h

namespace PresentedArrows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
  [cat : Category.{max u v} (RibbonGraphCat C)] (P : PresentedArrows C)
  {r s t : RibbonGraphCat C}

/-- Evaluation on an arrow, using any word presenting it. -/
noncomputable def evaluate (g : cat.toQuiver.Hom s t) : boundaryObject s ⟶ boundaryObject t :=
  evalWord (P.surjective g).choose

theorem evaluate_arrow (w : RibbonWord s t) : P.evaluate (P.arrow w) = evalWord w :=
  evalWord_congr ((P.eq_iff _ _).mp (P.surjective (P.arrow w)).choose_spec)

/-- Turaev's operator functor on the category presented by ribbon words. -/
noncomputable def operator : RibbonGraphCat C ⥤ C where
  obj := boundaryObject
  map := P.evaluate
  map_id s := by rw [← P.id, P.evaluate_arrow]; rfl
  map_comp f g := by
    obtain ⟨a, rfl⟩ := P.surjective f
    obtain ⟨b, rfl⟩ := P.surjective g
    rw [← P.comp, P.evaluate_arrow, P.evaluate_arrow, P.evaluate_arrow]
    rfl

theorem operator_map_arrow (w : RibbonWord s t) : P.operator.map (P.arrow w) = evalWord w :=
  P.evaluate_arrow w

end PresentedArrows

end Turaev94.OperatorProofs
