/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.CableResolution
public import Turaev94.KirbyCalculus.InvarianceProofs.MeridianBlock

/-!
# Resolving the open slide in a ribbon-word exterior

The two bent coupons can be placed between the same left, right, upper and
lower words as the straight strand. The evaluated weighted sum of the
resulting words is the evaluation with an identity in that box.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory MonoidalCategory TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C]
  [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- The two resolution coupons bent around the moving right strand. The
isomorphisms identify their incoming, intermediate, and outgoing boundaries. -/
noncomputable def cableResolutionWord (K : Type*) [CommRing K] [Linear K C] [MonoidalLinear K C]
    {X A B : C} {s t : List (SignedColor C)} (e : boundaryObject s ≅ B ⊗ Xᘁ)
    (v : boundaryObject t ≅ A) (g : A ⊗ X ⟶ B) (f : B ⟶ A ⊗ X) : RibbonWord s s :=
  (ofGenerator (.coupon (e.hom ≫ cableCapEquiv K A X B f ≫ v.inv))).comp
    (ofGenerator (.coupon (v.hom ≫ cableCupEquiv K A X B g ≫ e.inv)))

/-- The word identity for the cable resolution holds in any fixed tangle
exterior and for either orientation of the moving color through the choice of X. -/
theorem sum_colorDim_evalWord_cableResolution_in_context [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (X : C) (n : I → I → ℕ)
    (g : ∀ j k, Fin (n j k) → (F.obj j ⊗ X ⟶ F.obj k))
    (f : ∀ j k, Fin (n j k) → (F.obj k ⟶ F.obj j ⊗ X))
    (res : ∀ j, ∑ k, ∑ r, g j k r ≫ f j k r = 𝟙 (F.obj j ⊗ X)) (k : I)
    {s : List (SignedColor C)} {t : I → List (SignedColor C)} (e : boundaryObject s ≅ F.obj k ⊗ Xᘁ)
    (v : ∀ j, boundaryObject (t j) ≅ F.obj j) {l l' r r' u w : List (SignedColor C)}
    (left : RibbonWord l l') (right : RibbonWord r r') (below : RibbonWord u ((l ++ s) ++ r))
    (above : RibbonWord ((l' ++ s) ++ r') w) :
    ∑ j, F.colorDim j • ∑ a, evalWord
      ((cableResolutionWord K e (v j) (g j k a) (f j k a)).withExterior left right below above) =
      F.colorDim k • evalWord ((id s).withExterior left right below above) := by
  let frame (z : F.obj k ⊗ Xᘁ ⟶ F.obj k ⊗ Xᘁ) :=
    evalWord below ≫ ((boundaryAppendIso (l ++ s) r).hom ≫
      (((boundaryAppendIso l s).hom ≫ (evalWord left ⊗ₘ (e.hom ≫ z ≫ e.inv)) ≫
        (boundaryAppendIso l' s).inv) ⊗ₘ evalWord right) ≫ (boundaryAppendIso (l' ++ s) r').inv) ≫ evalWord above
  have word (j : I) (a : Fin (n j k)) :
      evalWord ((cableResolutionWord K e (v j) (g j k a) (f j k a)).withExterior left right below above) =
        frame (cableCapEquiv K (F.obj j) X (F.obj k) (f j k a) ≫ cableCupEquiv K (F.obj j) X (F.obj k) (g j k a)) := by
    simp only [withExterior,cableResolutionWord,evalWord,evalGenerator,frame,Category.assoc,Iso.inv_hom_id_assoc]
  have straight : evalWord ((id s).withExterior left right below above) = frame (𝟙 _) := by
    simp only [frame,withExterior,evalWord,Category.id_comp,Iso.hom_inv_id]
  have eq := congrArg frame (F.sum_colorDim_cableCap_comp_cableCup X n g f res k)
  simp only [word,straight]
  simpa only [frame,tensorHom_def,Preadditive.comp_sum,Preadditive.sum_comp,whiskerLeft_sum,
    sum_whiskerRight,MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul,Linear.smul_comp] using eq

end Turaev94.RibbonWord
