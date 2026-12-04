/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.MeridianBlock
public import Turaev94.KirbyCalculus.InvarianceProofs.JuxtapositionValue

/-!
# Surgery values of a displayed Fenn–Rourke insertion

Closing the local meridian calculation with the same exterior on every color gives
the positive Gauss factor on scalar surgery values. The new component can have
any label in the enlarged link.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection RibbonWord TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [Fintype I] [DecidableEq I] (F : ModularCategory K C I)
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m + 1)}

/-- For a fixed coloring of the original link, sum over the new meridian color
in closed realizations of the two sides of the local move. -/
theorem sum_colorDim_value_of_meridianBlock
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord)
    {b : Fin m → C} {c : I → Fin (m + 1) → C}
    (p : ColoredSurgeryProjection P b) (q : (i : I) → ColoredSurgeryProjection Q (c i))
    {l l' s r r' : List (SignedColor C)} (left : RibbonWord l l') (right : RibbonWord r r')
    (below : RibbonWord [] ((l ++ s) ++ r)) (above : RibbonWord ((l' ++ s) ++ r') [])
    (old : ((RibbonWord.id s).withExterior left right below above).Realizes p.whole.isotopyClass)
    (new : ∀ i, ((positiveMeridianBlock s (F.obj i)).withExterior left right below above).Realizes
      (q i).whole.isotopyClass) :
    ∑ i, F.colorDim i * (q i).value F.toTuraevColors =
      F.framedUnknotSum 1 * p.value F.toTuraevColors := by
  have ho : p.value F.toTuraevColors • 𝟙 (𝟙_ C) = evalWord ((RibbonWord.id s).withExterior left right below above) :=
    congrArg End.asHom (algebraMap_value_of_realizes F.toTuraevColors complete p old)
  have hn (i : I) : (q i).value F.toTuraevColors • 𝟙 (𝟙_ C) =
      evalWord ((positiveMeridianBlock s (F.obj i)).withExterior left right below above) :=
    congrArg End.asHom (algebraMap_value_of_realizes F.toTuraevColors complete (q i) (new i))
  apply F.unitSchur.injective
  apply End.ext
  change (∑ i, F.colorDim i * (q i).value F.toTuraevColors) • 𝟙 (𝟙_ C) =
    (F.framedUnknotSum 1 * p.value F.toTuraevColors) • 𝟙 (𝟙_ C)
  simp only [Finset.sum_smul,mul_smul,ho,hn]
  exact sum_colorDim_evalWord_positiveMeridianBlock_in_context F s left right below above

/-- Summing the fixed-color meridian identity over the other components gives the
full unnormalized Kirby sum, for any labeling of the inserted link. -/
theorem kirbySum_eq_gauss_mul_of_meridian_sum
    (labels : Fin (m + 1) ≃ Fin (m + 1))
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin (m + 1) → I) → ColoredSurgeryProjection Q (F.obj ∘ c))
    (meridian : ∀ c : Fin m → I, ∑ i, F.colorDim i *
      (q (Fin.cons i c ∘ labels.symm)).value F.toTuraevColors =
      F.framedUnknotSum 1 * (p c).value F.toTuraevColors) :
    kirbySum F.toTuraevColors q = F.framedUnknotSum 1 * kirbySum F.toTuraevColors p := by
  classical
  let e := (Fin.consEquiv fun _ : Fin (m + 1) ↦ I).trans (labels.arrowCongr (Equiv.refl I))
  let term (c : Fin (m + 1) → I) := (∏ j, F.colorDim (c j)) * (q c).value F.toTuraevColors
  change ∑ c, term c = _
  rw [← e.sum_comp term,Fintype.sum_prod_type,Finset.sum_comm]
  unfold kirbySum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have weight (i : I) : ∏ j, F.colorDim ((e (i,c)) j) =
      F.colorDim i * ∏ j, F.colorDim (c j) := by
    rw [← labels.prod_comp (fun j ↦ F.colorDim (e (i,c) j))]
    have atLabel (j : Fin (m + 1)) : e (i,c) (labels j) = (Fin.cons i c : Fin (m+1) → I) j :=
      congrArg (Fin.cons i c : Fin (m+1) → I) (labels.symm_apply_apply j)
    simp only [atLabel,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  change ∑ i, (∏ j, F.colorDim ((e (i,c)) j)) * (q (e (i,c))).value F.toTuraevColors = _
  simp only [weight]
  change ∑ i, (F.colorDim i * ∏ j, F.colorDim (c j)) *
    (q (Fin.cons i c ∘ labels.symm)).value F.toTuraevColors = _
  simp only [mul_comm (F.colorDim _) (∏ j, _),mul_assoc,← Finset.mul_sum,meridian]
  ring

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
