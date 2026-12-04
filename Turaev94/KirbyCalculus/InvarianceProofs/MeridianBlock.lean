/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.EncirclingWord
import all Turaev94.RibbonGraphs.WordEvalProofs.Coupons
import all Turaev94.RibbonGraphs.WordEvalProofs.Monoidal

/-!
# Positive meridian around an ordered block of signed strands

In the local word of Turaev II.3.3 the meridian is the last strand in a full
twist and closes on the right. Summing its color leaves the identity on the
entire ordered boundary multiplied by the positive Gauss sum.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory MonoidalCategory ExactPairing TauCeti SignedColor WordEvalProofs

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Place a tangle word between fixed left and right words and compose with
the exterior below and above the box. -/
def withExterior {s t l l' r r' u v : List (SignedColor C)} (box : RibbonWord s t)
    (left : RibbonWord l l') (right : RibbonWord r r') (below : RibbonWord u ((l ++ s) ++ r))
    (above : RibbonWord ((l' ++ t) ++ r') v) : RibbonWord u v :=
  below.comp (((left.tensor box).tensor right).comp above)

/-- Cup, full positive block twist and cap in the local Fenn–Rourke tangle. -/
def positiveMeridianBlock (s : List (SignedColor C)) (X : C) : RibbonWord s s :=
  let middle := ((fullTwist .pos (s ++ [down X])).tensor (id [up X])).castBoundary
    (List.append_assoc ..) (List.append_assoc ..)
  (((id s).tensor (cup X)).comp (middle.comp ((id s).tensor (capNeg X)))).castBoundary
    (List.append_nil _) (List.append_nil _)

variable [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]

attribute [local instance] pivotalOfBalanced

private theorem evalWord_positiveMeridianBlock (s : List (SignedColor C)) (X : C) :
    evalWord (positiveMeridianBlock s X) =
      partialTraceRight X (BalancedCategory.twist.hom.app (boundaryObject s ⊗ X)) := by
  let B := boundaryObject s
  let a := down X
  let b := up X
  have assoc := boundary_append_assoc s [a] [b]
  have right := boundary_append_nil s
  let cut := boundaryAppendIso (s ++ [a]) [b] ≪≫
    whiskerRightIso (boundaryAppendIso s [a]) (boundaryObject [b]) ≪≫
    α_ B (boundaryObject [a]) (boundaryObject [b]) ≪≫
    (whiskerLeftIso B (boundaryAppendIso [a] [b])).symm ≪≫
    (boundaryAppendIso s ([a] ++ [b])).symm
  have ha : eqToIso (congrArg boundaryObject (List.append_assoc s [a] [b])) = cut := by
    apply Iso.ext
    apply (cancel_mono (boundaryAppendIso s ([a] ++ [b])).hom).mp
    apply (cancel_mono (B ◁ (boundaryAppendIso [a] [b]).hom)).mp
    simpa [cut,Category.assoc] using assoc
  let un := boundaryAppendIso s [] ≪≫ ρ_ B
  have hu : eqToIso (congrArg boundaryObject (List.append_nil s)) = un := Iso.ext right
  have cap : @evaluation C _ _ Xᘁ X (pivotalExactPairing X) =
      BalancedCategory.twist.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
    rw [pivotalExactPairing_evaluation,pivotalOfBalanced_pivotalIsoApp_hom,comp_whiskerRight]
    exact (Category.assoc ..).trans (congrArg (_ ≫ ·) (drinfeldIso_hom_comp_evaluation X))
  have twist := BalancedCategory.twist.hom.naturality (splitLast s (down X)).hom
  dsimp only [Functor.id_map] at twist
  unfold positiveMeridianBlock
  simp only [eval_castBoundary, evalWord, eval_fullTwist, tensorHom_id, id_tensorHom]
  rw [partialTraceRight,cap]
  have turnEq : (turn .pos).hom.app (boundaryObject (s ++ [a])) =
      (splitLast s a).hom ≫ BalancedCategory.twist.hom.app (boundaryObject s ⊗ a.object) ≫ (splitLast s a).inv := by
    rw [← Category.assoc,twist,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [turnEq]
  have nilBack := congrArg Iso.inv hu
  have nilFwd := congrArg Iso.hom hu
  have assocBack := congrArg Iso.inv ha
  have assocFwd := congrArg Iso.hom ha
  dsimp only [eqToIso] at nilBack nilFwd assocBack assocFwd
  rw [nilBack,nilFwd,assocBack,assocFwd]
  dsimp only [B,a,b,cut,un,splitLast,whiskerLeftIso,whiskerRightIso,Iso.trans,Iso.symm]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,comp_whiskerRight]
  dsimp only [capNeg,evalWord,evalGenerator,boundaryPairIso,boundaryAppendIso,boundaryObject,
    SignedColor.object,List.cons_append,List.nil_append,whiskerLeftIso,Iso.trans,Iso.symm,B,a,b]
  have cancel : (boundaryAppendIso s [down X]).inv ▷ (Xᘁ ⊗ 𝟙_ C) ≫
      (boundaryAppendIso s [down X]).hom ▷ (Xᘁ ⊗ 𝟙_ C) = 𝟙 _ :=
    (whiskerRightIso (boundaryAppendIso s [down X]) (Xᘁ ⊗ 𝟙_ C)).inv_hom_id
  erw [Iso.inv_hom_id_assoc (boundaryAppendIso s [down X,up X]),
    reassoc_of% cancel, reassoc_of% cancel]
  monoidal

variable {K I : Type*} [CommRing K] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
  [MonoidalLinear K C] [Fintype I] [DecidableEq I]

/-- The meridian color sum for the full signed block, including the empty boundary. -/
theorem sum_colorDim_evalWord_positiveMeridianBlock (F : ModularCategory K C I)
    (s : List (SignedColor C)) :
    ∑ i, F.colorDim i • evalWord (positiveMeridianBlock s (F.obj i)) =
      F.framedUnknotSum 1 • 𝟙 (boundaryObject s) := by
  let B := boundaryObject s
  let mer (i : I) : B ⊗ 𝟙_ C ⟶ B ⊗ 𝟙_ C := evalWord (positiveMeridian B (F.obj i))
  have sum : ∑ i, F.colorDim i • mer i = F.framedUnknotSum 1 • 𝟙 (B ⊗ 𝟙_ C) :=
    sum_colorDim_evalWord_positiveMeridian F B
  have eq (i : I) : evalWord (positiveMeridianBlock s (F.obj i)) =
      (ρ_ B).inv ≫ mer i ≫ (ρ_ B).hom := by
    have single : mer i = (ρ_ B).hom ≫ partialTraceRight (F.obj i)
        (BalancedCategory.twist.hom.app (B ⊗ F.obj i)) ≫ (ρ_ B).inv := by
      rw [BalancedCategory.twist_tensor]
      exact evalWord_positiveMeridian B (F.obj i)
    rw [single,evalWord_positiveMeridianBlock]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  calc
    _ = (ρ_ B).inv ≫ (∑ i, F.colorDim i • mer i) ≫ (ρ_ B).hom := by
      simp only [eq,Preadditive.comp_sum,Preadditive.sum_comp,Linear.smul_comp,Linear.comp_smul]
    _ = _ := by rw [sum,Linear.smul_comp,Category.id_comp,Linear.comp_smul,Iso.inv_hom_id]

/-- Evaluation of the meridian color sum with exterior words above, below and on
both sides of the local tangle box. -/
theorem sum_colorDim_evalWord_positiveMeridianBlock_in_context (F : ModularCategory K C I)
    (s : List (SignedColor C)) {l l' r r' u v : List (SignedColor C)}
    (left : RibbonWord l l') (right : RibbonWord r r') (below : RibbonWord u ((l ++ s) ++ r))
    (above : RibbonWord ((l' ++ s) ++ r') v) :
    ∑ i, F.colorDim i • evalWord ((positiveMeridianBlock s (F.obj i)).withExterior left right below above) =
      F.framedUnknotSum 1 • evalWord ((id s).withExterior left right below above) := by
  let frame (f : boundaryObject s ⟶ boundaryObject s) :=
    evalWord below ≫ ((boundaryAppendIso (l ++ s) r).hom ≫
      (((boundaryAppendIso l s).hom ≫ (evalWord left ⊗ₘ f) ≫ (boundaryAppendIso l' s).inv) ⊗ₘ
        evalWord right) ≫ (boundaryAppendIso (l' ++ s) r').inv) ≫ evalWord above
  have linear (d : I → K) (f : I → (boundaryObject s ⟶ boundaryObject s)) :
      ∑ i, d i • frame (f i) = frame (∑ i, d i • f i) := by
    simp only [frame,tensorHom_def,Preadditive.comp_sum,Preadditive.sum_comp,
      whiskerLeft_sum,sum_whiskerRight,
      MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,Linear.comp_smul,Linear.smul_comp]
  change ∑ i, F.colorDim i • frame (evalWord (positiveMeridianBlock s (F.obj i))) =
    F.framedUnknotSum 1 • frame (𝟙 _)
  rw [linear,sum_colorDim_evalWord_positiveMeridianBlock]
  simp only [frame,tensorHom_def,MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul,Linear.smul_comp]

end Turaev94.RibbonWord
