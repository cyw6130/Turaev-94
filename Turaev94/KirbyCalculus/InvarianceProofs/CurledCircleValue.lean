/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.KirbyCircleWord
import Turaev94.RibbonGraphs.WordEvalProofs.Elementary

/-!
# Evaluation of the three local words of the curled unknot

The lower and upper bends are the opposite cup and cap. Between them the
two oppositely directed strands cross once. Naturality cancels the two
twists contributed by the bends, and balancing identifies the remaining
closed crossing with the trace of the prescribed BalancedCategory.twist.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.KirbySign

open CategoryTheory MonoidalCategory BraidedCategory TauCeti RibbonWord SignedColor
open WordEvalProofs BalancedCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The minimum, mixed crossing and maximum read on the curled circle. -/
def curledCircleWord (s : KirbySign) (X : C) : RibbonWord ([] : List (SignedColor C)) [] :=
  let crossingSign := match s with | .positive => CrossingSign.neg | .negative => .pos
  (cupNeg X).comp ((crossing crossingSign (.up X) (.down X)).comp (capNeg X))

variable [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]

/-- The three local words evaluate to the trace of the same signed twist as
the one-strand closure. -/
theorem evalWord_curledCircleWord (s : KirbySign) (X : C) :
    evalWord (s.curledCircleWord X) = evalWord (s.circleWord X) := by
  let a := (β_ X Xᘁ)
  let b := (β_ Xᘁ X)
  let θ : X ⟶ X := BalancedCategory.twist.hom.app X
  let θ' : X ⟶ X := BalancedCategory.twist.inv.app X
  let middle := match s with | .positive => a.inv | .negative => b.hom
  have read : evalWord (s.curledCircleWord X) =
      η_ X Xᘁ ≫ b.inv ≫ Xᘁ ◁ θ' ≫ middle ≫ θ ▷ Xᘁ ≫ a.hom ≫ ε_ X Xᘁ := by
    cases s <;> dsimp only [curledCircleWord,evalWord] <;> rw [eval_crossing] <;>
      dsimp only [cupNeg,capNeg,evalWord,evalGenerator,boundaryPairIso,boundaryAppendIso,boundaryObject,
        SignedColor.object,List.cons_append,List.nil_append,whiskerLeftIso,Iso.trans,Iso.symm,
        braid,signedBraiding,reverseBraiding,a,b,θ,θ',middle] <;> monoidal
  rw [read,evalWord_circleWord,ribbonTrace_eq]
  have cancel : θ' ≫ θ = 𝟙 X := Iso.inv_hom_id_app BalancedCategory.twist X
  have cancelW : θ' ▷ Xᘁ ≫ θ ▷ Xᘁ = 𝟙 (X ⊗ Xᘁ) := by rw [← comp_whiskerRight,cancel,id_whiskerRight]
  cases s with
  | positive =>
    change η_ X Xᘁ ≫ b.inv ≫ Xᘁ ◁ θ' ≫ a.inv ≫ θ ▷ Xᘁ ≫ a.hom ≫ ε_ X Xᘁ =
      η_ X Xᘁ ≫ θ ▷ Xᘁ ≫ θ ▷ Xᘁ ≫ a.hom ≫ ε_ X Xᘁ
    have move : Xᘁ ◁ θ' ≫ a.inv = a.inv ≫ θ' ▷ Xᘁ := braiding_inv_naturality_right _ θ'
    rw [reassoc_of% move,reassoc_of% cancelW,Iso.inv_hom_id_assoc]
    dsimp only [a,b,θ]
    rw [comp_inv_braiding_assoc, tensorHom_def']
    simp only [Category.assoc]
    rw [reassoc_of% RibbonCategory.coevaluation_comp_twist X]
  | negative =>
    change η_ X Xᘁ ≫ b.inv ≫ Xᘁ ◁ θ' ≫ b.hom ≫ θ ▷ Xᘁ ≫ a.hom ≫ ε_ X Xᘁ =
      η_ X Xᘁ ≫ θ' ▷ Xᘁ ≫ θ ▷ Xᘁ ≫ a.hom ≫ ε_ X Xᘁ
    have move : Xᘁ ◁ θ' ≫ b.hom = b.hom ≫ θ' ▷ Xᘁ := braiding_naturality_right _ θ'
    rw [reassoc_of% move,Iso.inv_hom_id_assoc]

end Turaev94.KirbyCalculus.KirbySign
