/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.Encircling
public import Turaev94.RibbonGraphs.DiagramRelations

/-!
# The local word for positive Fenn–Rourke insertion

Close the meridian strand around two positive crossings. The open strand
and the meridian each receive one positive twist. Summing the resulting
endomorphisms over the meridian color multiplies the identity on the open
object by the positive Gauss sum, as in Turaev II.3.3.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory MonoidalCategory ExactPairing TauCeti SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Close the right strand of a two-strand word, leaving the left strand open. -/
def closeRight {A B X : C} (w : RibbonWord [down A,down X] [down B,down X]) :
    RibbonWord [down A] [down B] :=
  ((id [down A]).tensor (cup X)).comp ((w.tensor (id [up X])).comp ((id [down B]).tensor (capNeg X)))

/-- The positively framed meridian and positive full twist, with the open strands
carrying the object A. -/
def positiveMeridian (A X : C) : RibbonWord [down A] [down A] :=
  (((twist .pos A).tensor (twist .pos X)).comp
    ((xCross .pos A X).comp (xCross .pos X A))).closeRight

variable [BraidedCategory C] [BalancedCategory C]

attribute [local instance] pivotalOfBalanced

/-- The right closure realizes the pivotal partial trace under the singleton boundary isomorphisms. -/
theorem evalWord_closeRight {A B X : C} (w : RibbonWord [down A,down X] [down B,down X])
    {f : A ⊗ X ⟶ B ⊗ X} (hw : evalWord w = (boundaryPairIso (down A) (down X)).hom ≫
      f ≫ (boundaryPairIso (down B) (down X)).inv) :
    evalWord w.closeRight = (ρ_ A).hom ≫ partialTraceRight X f ≫ (ρ_ B).inv := by
  have cap : @evaluation C _ _ Xᘁ X (pivotalExactPairing X) =
      BalancedCategory.twist.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
    rw [pivotalExactPairing_evaluation,pivotalOfBalanced_pivotalIsoApp_hom,comp_whiskerRight]
    exact (Category.assoc ..).trans (congrArg (_ ≫ ·) (drinfeldIso_hom_comp_evaluation X))
  rw [partialTraceRight,cap]
  dsimp only [closeRight,capNeg,evalWord,evalGenerator]
  rw [hw]
  dsimp only [boundaryPairIso,boundaryAppendIso,boundaryObject,SignedColor.object,List.cons_append,
    List.nil_append,whiskerLeftIso,Iso.trans,Iso.symm]
  monoidal

/-- Evaluating the single-strand meridian closes the monodromy after twisting both strands. -/
theorem evalWord_positiveMeridian (A X : C) :
    evalWord (positiveMeridian A X) = (ρ_ A).hom ≫ partialTraceRight X
      ((BalancedCategory.twist.hom.app A ⊗ₘ BalancedCategory.twist.hom.app X) ≫ monodromy A X) ≫
      (ρ_ A).inv := by
  apply evalWord_closeRight
  dsimp only [evalWord,evalGenerator,boundaryPairIso,boundaryAppendIso,boundaryObject,SignedColor.object,
    List.cons_append,List.nil_append,whiskerLeftIso,Iso.trans,Iso.symm,monodromy]
  monoidal

variable [RibbonCategory C] {K I : Type*} [CommRing K] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
  [MonoidalLinear K C] [Fintype I] [DecidableEq I]

/-- The Kirby-color sum of the actual cup, twists, crossings and cap in the local word.
The object on the open strand is arbitrary. -/
theorem sum_colorDim_evalWord_positiveMeridian (F : ModularCategory K C I) (A : C) :
    ∑ i, F.colorDim i • evalWord (positiveMeridian A (F.obj i)) =
      F.framedUnknotSum 1 • 𝟙 (boundaryObject [down A]) := by
  have term (i : I) : evalWord (positiveMeridian A (F.obj i)) =
      (F.twistUnit i).val • ((ρ_ A).hom ≫ BalancedCategory.twist.hom.app A ≫
        hopfOperator (F.obj i) A ≫ (ρ_ A).inv) := by
    have twist := congrArg End.asHom (F.algebraMap_twistUnit i)
    change (F.twistUnit i).val • 𝟙 (F.obj i) = BalancedCategory.twist.hom.app (F.obj i) at twist
    rw [evalWord_positiveMeridian,← twist,tensorHom_def,MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id,Linear.comp_smul,Category.comp_id,Linear.smul_comp]
    have linear (x : K) (f : A ⊗ F.obj i ⟶ A ⊗ F.obj i) :
        partialTraceRight (F.obj i) (x • f) = x • partialTraceRight (F.obj i) f := by
      simp only [partialTraceRight,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,Linear.comp_smul]
    rw [linear,partialTraceRight_whiskerRight_comp]
    simp only [hopfOperator,Linear.smul_comp,Linear.comp_smul,Category.assoc]
    rfl
  simp only [term]
  change ∑ i, F.colorDim i • ((F.twistUnit i).val • ((ρ_ A).hom ≫
    BalancedCategory.twist.hom.app A ≫ hopfOperator (F.obj i) A ≫ (ρ_ A).inv)) =
      F.framedUnknotSum 1 • 𝟙 (A ⊗ 𝟙_ C)
  simp only [smul_smul,mul_comm (F.colorDim _)]
  have pull (i : I) (x : K) : x • ((ρ_ A).hom ≫ BalancedCategory.twist.hom.app A ≫
      hopfOperator (F.obj i) A ≫ (ρ_ A).inv) =
      (ρ_ A).hom ≫ BalancedCategory.twist.hom.app A ≫ (x • hopfOperator (F.obj i) A) ≫ (ρ_ A).inv := by
    simp only [Linear.comp_smul,Linear.smul_comp]
  simp only [pull]
  rw [← Preadditive.comp_sum,← Preadditive.comp_sum,← Preadditive.sum_comp,
    F.sum_twist_colorDim_hopfOperator]
  simp only [Linear.smul_comp,Linear.comp_smul,Iso.hom_inv_id_app_assoc,Iso.hom_inv_id]

end Turaev94.RibbonWord
