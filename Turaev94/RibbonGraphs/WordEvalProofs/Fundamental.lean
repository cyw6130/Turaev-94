/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations
import Turaev94.RibbonGraphs.WordEvalProofs.Duality
import Turaev94.RibbonGraphs.WordEvalProofs.Elementary

/-!
# Evaluation respects the fundamental relations

The finite words of I.(3.2.a–h) evaluate to the corresponding identities in
the target ribbon category, conjugated by the boundary unitors.
-/

@[expose] public section

namespace Turaev94.WordEvalProofs

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing TauCeti RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C]

private theorem eval_braidTriple (U V W : C) :
    evalWord (braidTriple true U V W) = evalWord (braidTriple false U V W) := by
  simp only [braidTriple, Bool.false_eq_true, ↓reduceIte]
  dsimp only [evalWord, evalGenerator, boundaryPairIso, boundaryAppendIso, boundaryObject,
    SignedColor.object, List.cons_append, List.nil_append, whiskerLeftIso, Iso.trans, Iso.symm]
  have h := congrArg (fun k : U ⊗ V ⊗ W ⟶ W ⊗ V ⊗ U =>
    𝟙 (U ⊗ V ⊗ W ⊗ 𝟙_ C) ⊗≫ k ⊗≫ 𝟙 (W ⊗ V ⊗ U ⊗ 𝟙_ C)) (yang_baxter U V W).symm
  refine Eq.trans ?_ (h.trans ?_) <;> monoidal

private theorem eval_slideTwist (sign : CrossingSign) (V W : C) :
    evalWord (((RibbonWord.id [down V]).tensor (twist .pos W)).comp (xCross sign V W)) =
      evalWord ((xCross sign V W).comp ((twist .pos W).tensor (RibbonWord.id [down V]))) := by
  let θ : W ⟶ W := BalancedCategory.twist.hom.app W
  have h := congrArg (fun k : V ⊗ W ⟶ W ⊗ V =>
    𝟙 (V ⊗ W ⊗ 𝟙_ C) ⊗≫ k ⊗≫ 𝟙 (W ⊗ V ⊗ 𝟙_ C))
    (@braiding_naturality_right C _ _ (signedBraiding sign) V W W θ)
  refine Eq.trans ?_ (h.trans ?_)
  all_goals
    cases sign <;>
      dsimp only [evalWord, evalGenerator, boundaryPairIso, boundaryAppendIso, boundaryObject,
        SignedColor.object, List.cons_append, List.nil_append, whiskerLeftIso, Iso.trans, Iso.symm,
        θ, signedBraiding, reverseBraiding] <;>
      monoidal

variable [RibbonCategory C]

/-- Evaluation identifies the two sides of each local tangle relation. -/
theorem eval_fundamental_relation {s t : List (SignedColor C)} {f g : RibbonWord s t}
    (h : FundamentalRelation f g) : evalWord f = evalWord g := by
  cases h with
  | yangBaxter => apply eval_braidTriple
  | snakeDown V =>
    dsimp only [evalWord, evalGenerator, boundaryPairIso, boundaryAppendIso, boundaryObject,
      SignedColor.object, List.cons_append, List.nil_append, whiskerLeftIso, Iso.trans, Iso.symm]
    calc
      _ = 𝟙 _ ⊗≫ (η_ V Vᘁ ▷ V ⊗≫ V ◁ ε_ V Vᘁ) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  | snakeUp V =>
    dsimp only [evalWord, evalGenerator, boundaryPairIso, boundaryAppendIso, boundaryObject,
      SignedColor.object, List.cons_append, List.nil_append, whiskerLeftIso, Iso.trans, Iso.symm]
    calc
      _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V Vᘁ ⊗≫ ε_ V Vᘁ ▷ Vᘁ) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  | crossPosNeg | crossNegPos | twistPosNeg | twistNegPos =>
    dsimp only [evalWord, evalGenerator, boundaryPairIso, boundaryObject, SignedColor.object,
      whiskerLeftIso]
    simp
  | slideTwist => apply eval_slideTwist
  | mixedLeft sign V W | mixedRight sign V W =>
    cases sign <;> simp only [evalWord, CrossingSign.reverse, eval_y] <;>
      dsimp +instances only [braid, signedBraiding, reverseBraiding, Iso.symm] <;>
      dsimp only [evalGenerator, boundaryPairIso, boundaryObject, SignedColor.object,
        whiskerLeftIso] <;> simp
  | twistSquared V =>
    unfold doubleCurl
    dsimp only [evalWord, evalGenerator, boundaryPairIso, boundaryAppendIso, boundaryObject,
      SignedColor.object, List.cons_append, List.nil_append, whiskerLeftIso, Iso.trans, Iso.symm]
    have h := congrArg (fun k : V ⟶ V => (ρ_ V).hom ≫ k ≫ (ρ_ V).inv)
      (double_curl_eq_twist_squared V).symm
    refine Eq.trans ?_ (h.trans ?_) <;> monoidal

end Turaev94.WordEvalProofs
