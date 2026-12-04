/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.MultiplicityProofs.HopfOperator
import Turaev94.ModularCategories.ModularProofs.Balancing

/-!
# The positively framed encircling circle

Turaev II.3.3, Figures 3.3–3.5. The positive Gauss sum times the inverse twist
is the endomorphism of an arbitrary object obtained by summing the encircling
operators with the dimension and positive framing weights. Domination extends
the calculation on simple colors to the object carried by a bunch of strands.
-/

@[expose] public section

namespace Turaev94.ModularCategory

open CategoryTheory MonoidalCategory TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [Fintype I] [DecidableEq I] (F : ModularCategory K C I)

attribute [local instance] pivotalOfBalanced

/-- The coefficient of the positive Kirby circle encircling a simple color. -/
theorem sum_twist_colorDim_hopfScalar (j : I) :
    ∑ i, ((F.twistUnit i).val * F.colorDim i) * F.hopfScalar (F.obj i) j =
      F.framedUnknotSum 1 * (F.twistUnit j).inv := by
  apply (F.isUnit_colorDim j).mul_left_inj.mp
  rw [Finset.sum_mul]
  calc
    _ = ∑ i, ((F.twistUnit i).val * F.colorDim i) * F.hopfLinkMatrix i j := by
      simp only [F.hopfLinkMatrix_eq_hopfScalar_mul, mul_assoc]
    _ = _ := by rw [F.sum_twist_colorDim_hopfLinkMatrix]; ring

private theorem inv_twist_smul_id (j : I) :
    (F.twistUnit j).inv • 𝟙 (F.obj j) = BalancedCategory.twist.inv.app (F.obj j) := by
  apply (cancel_mono (BalancedCategory.twist.hom.app (F.obj j))).mp
  have ht := congrArg End.asHom (F.algebraMap_twistUnit j)
  change (F.twistUnit j).val • 𝟙 (F.obj j) = BalancedCategory.twist.hom.app (F.obj j) at ht
  rw [Iso.inv_hom_id_app, ← ht, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    smul_smul, Units.inv_val, one_smul]
  rfl

/-- The open tangle of Figure II.3.3 on a simple strand. -/
theorem sum_twist_colorDim_hopfOperator_obj (j : I) :
    ∑ i, ((F.twistUnit i).val * F.colorDim i) • hopfOperator (F.obj i) (F.obj j) =
      F.framedUnknotSum 1 • BalancedCategory.twist.inv.app (F.obj j) := by
  simp only [F.hopfOperator_eq_smul, smul_smul, ← Finset.sum_smul, F.sum_twist_colorDim_hopfScalar,
    ← F.inv_twist_smul_id, smul_smul]

/-- The encircling formula on the object carried by any collection of strands. -/
theorem sum_twist_colorDim_hopfOperator (X : C) :
    ∑ i, ((F.twistUnit i).val * F.colorDim i) • hopfOperator (F.obj i) X =
      F.framedUnknotSum 1 • BalancedCategory.twist.inv.app X := by
  obtain ⟨n, s, g, f, h⟩ := F.dominates X
  have on_color (k : Fin n) :
      f k ≫ (∑ i, ((F.twistUnit i).val * F.colorDim i) • hopfOperator (F.obj i) X) =
        f k ≫ (F.framedUnknotSum 1 • BalancedCategory.twist.inv.app X) := by
    simp only [Preadditive.comp_sum, Linear.comp_smul, hopfOperator_naturality,
      ← Linear.smul_comp, ← Preadditive.sum_comp, F.sum_twist_colorDim_hopfOperator_obj]
    simp only [Linear.smul_comp]
    exact congrArg (F.framedUnknotSum 1 • ·) (BalancedCategory.twist.inv.naturality (f k)).symm
  calc
    _ = (∑ k, g k ≫ f k) ≫ _ := by rw [h, Category.id_comp]
    _ = (∑ k, g k ≫ f k) ≫ (F.framedUnknotSum 1 • BalancedCategory.twist.inv.app X) := by
      simp only [Preadditive.sum_comp, Category.assoc, on_color]
    _ = _ := by rw [h, Category.id_comp]

/-- A full positive twist of the strands cancels the inverse twist from the encircling
circle. The formula allows an arbitrary coupon on the strands. -/
theorem sum_twist_colorDim_trace_encircling {X : C} (w : X ⟶ X) :
    ∑ i, ((F.twistUnit i).val * F.colorDim i) *
      F.scalarTrace (w ≫ BalancedCategory.twist.hom.app X ≫ hopfOperator (F.obj i) X) =
        F.framedUnknotSum 1 * F.scalarTrace w := by
  rw [← F.scalarTrace_smul]
  simp only [← F.scalarTrace_smul, ← Linear.comp_smul, ← Preadditive.comp_sum,
    ← F.scalarTrace_sum]
  rw [F.sum_twist_colorDim_hopfOperator, Linear.comp_smul, Iso.hom_inv_id_app, Linear.comp_smul]
  change F.scalarTrace (_ • (w ≫ 𝟙 X)) = _
  rw [Category.comp_id]

end Turaev94.ModularCategory
