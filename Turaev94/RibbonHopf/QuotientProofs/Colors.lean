/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.MultiplicityProofs.Schur
public import Turaev94.RibbonHopf.QuotientProofs.TraceIdeal

/-!
# Dimensions and negligible color endomorphisms

Closing the second strand of the Hopf link expresses every entry in a row as a
multiple of the corresponding color dimension. Nondegeneracy then makes that
dimension a unit over the original commutative ground ring (Turaev II.1.4, XI.4.3.2).
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

namespace TuraevColors

variable (F : TuraevColors K C I)

/-- The partial trace of monodromy is scalar on the first color. -/
theorem colorDim_dvd_hopfLinkMatrix (i j : I) : F.colorDim i ∣ F.hopfLinkMatrix i j := by
  let m := (β_ (F.obj i) (F.obj j)).hom ≫ (β_ (F.obj j) (F.obj i)).hom
  obtain ⟨k, hk⟩ := (F.schur i).surjective (End.of (rightPartialTrace m))
  have h : k • 𝟙 (F.obj i) = rightPartialTrace m := congrArg End.asHom hk
  refine ⟨k, ?_⟩
  change F.scalarTrace m = F.colorDim i * k
  calc
    F.scalarTrace m = F.scalarTrace (rightPartialTrace m) := by
      apply F.unitSchur.injective
      rw [F.algebraMap_scalarTrace, F.algebraMap_scalarTrace, ribbonTrace_rightPartialTrace]
    _ = _ := by
      rw [← h, F.scalarTrace_smul, mul_comm]
      rfl

end TuraevColors

namespace QuasimodularCategory

variable [Fintype I] [DecidableEq I] (Q : QuasimodularCategory K C I)

/-- Nondegeneracy makes every color dimension a unit, by multilinearity in its row. -/
theorem isUnit_colorDim (i : I) : IsUnit (Q.colorDim i) := by
  let S := Q.hopfLinkMatrix
  choose r hr using Q.colorDim_dvd_hopfLinkMatrix i
  have row : S i = Q.colorDim i • r := funext hr
  apply isUnit_of_dvd_unit _ Q.nondegenerate
  refine ⟨(S.updateRow i r).det, ?_⟩
  change S.det = _
  calc
    S.det = (S.updateRow i (S i)).det := by rw [Matrix.updateRow_eq_self]
    _ = _ := by rw [row, Matrix.det_updateRow_smul]

/-- On a scalar color the trace radical has trivial endomorphism group. -/
theorem eq_zero_of_negligible {i : I} {f : Q.obj i ⟶ Q.obj i} (hf : IsNegligibleMorphism f) :
    f = 0 := by
  obtain ⟨k, hk⟩ := (Q.schur i).surjective (End.of f)
  have h : k • 𝟙 (Q.obj i) = f := congrArg End.asHom hk
  have ht := hf (𝟙 _)
  rw [Category.comp_id] at ht
  have hzero : Q.scalarTrace f = 0 := by
    apply Q.unitSchur.injective
    rw [map_zero, Q.algebraMap_scalarTrace]
    exact congrArg End.of ht
  rw [← h, Q.scalarTrace_smul] at hzero
  have hk₀ : k = 0 := (Q.isUnit_colorDim i).mul_right_cancel (hzero.trans (zero_mul _).symm)
  rw [← h, hk₀, zero_smul]

end QuasimodularCategory

end Turaev94
