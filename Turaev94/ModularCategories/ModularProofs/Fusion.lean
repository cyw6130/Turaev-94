/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Multiplicity
public import Turaev94.ModularCategories.MultiplicityProofs.ModularSchur
import Turaev94.ModularCategories.MultiplicityProofs.HopfMultiplicity
import Turaev94.ModularCategories.MultiplicityProofs.TracePairing

/-!
# Rigidity and the characters of the fusion matrices
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K]

private theorem moduleDim_congr {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] [Module.Finite K M] [Module.Projective K M]
    [Module.Finite K N] [Module.Projective K N] (e : M ≃ₗ[K] N) :
    moduleDim K M = moduleDim K N := by
  simpa [moduleDim] using (LinearMap.projectiveTrace_conj (R := K) LinearMap.id e).symm

private theorem moduleDim_dual {M : Type*} [AddCommGroup M] [Module K M]
    [Module.Finite K M] [Module.Projective K M] :
    moduleDim K (Module.Dual K M) = moduleDim K M := by
  have h (f : M →ₗ[K] M) : LinearMap.projectiveTrace K _ f.dualMap =
      LinearMap.projectiveTrace K M f := by
    induction f using LinearMap.induction_on_smulRight with
    | smulRight φ m =>
      have e : (φ.smulRight m).dualMap = (Module.Dual.eval K M m).smulRight φ := by
        ext l x
        simp [LinearMap.dualMap_apply, mul_comm]
      rw [e, LinearMap.projectiveTrace_smulRight, LinearMap.projectiveTrace_smulRight]
      rfl
    | add f g hf hg =>
      have e : (f + g).dualMap = f.dualMap + g.dualMap := by
        ext l x
        exact l.map_add _ _
      rw [e, map_add, map_add, hf, hg]
  exact h LinearMap.id

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
  [MonoidalLinear K C] {I : Type t}

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

namespace TuraevColors

variable (F : TuraevColors K C I)

theorem colorDim_dual (i : I) : F.colorDim (F.dual i) = F.colorDim i := by
  apply F.unitSchur.injective
  simp only [colorDim, algebraMap_scalarTrace, ribbonTrace, TauCeti.trace_id,
    quantumDim_congr (F.dualIso i), quantumDim_rightDual]

theorem hopfLinkMatrix_unitColor_left (i : I) : F.hopfLinkMatrix F.unitColor i = F.colorDim i := by
  unfold hopfLinkMatrix colorDim
  rw [F.unit_eq, braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  unfold scalarTrace ribbonTrace
  rw [TauCeti.trace_id, TauCeti.trace_id, quantumDim_congr (λ_ _)]

end TuraevColors

namespace ModularCategory

variable [Fintype I] [DecidableEq I] (F : ModularCategory K C I)

/-- Multiplication by a simple color on the finite family of multiplicities. -/
noncomputable def fusionMatrix (i : I) : Matrix I I K := F.toSemisimpleCategory.multiplicity i

theorem fusionMatrix_dual (i j k : I) : F.fusionMatrix i j k = F.fusionMatrix (F.dual i) k j := by
  let E := F.toSemisimpleCategory
  let V := E.obj
  let X := V (F.dual i) ⊗ V k
  let := (E.hom_finite_projective X (V j)).1
  let := (E.hom_finite_projective X (V j)).2
  let := (E.hom_finite_projective (V j) X).1
  let := (E.hom_finite_projective (V j) X).2
  let := (E.hom_finite_projective (V k) (V i ⊗ V j)).1
  let := (E.hom_finite_projective (V k) (V i ⊗ V j)).2
  let e : (V k ⟶ V i ⊗ V j) ≃ₗ[K] (X ⟶ V j) :=
    (tensorLeftHomLinearEquiv K (V k) (V i) (V i)ᘁ (V j)).symm.trans
      (Linear.homCongr K (whiskerRightIso (F.dualIso i).symm (V k)) (Iso.refl (V j)))
  change moduleDim K (V k ⟶ V i ⊗ V j) = moduleDim K (V j ⟶ X)
  exact (moduleDim_congr e).trans ((moduleDim_dual (M := X ⟶ V j)).symm.trans
    (moduleDim_congr (E.schurPairingEquiv j X)).symm)

theorem fusionMatrix_unitColor_right (i j : I) :
    F.fusionMatrix i F.unitColor j = (1 : Matrix I I K) i j := by
  let E := F.toSemisimpleCategory
  let e : E.obj i ⊗ E.obj E.unitColor ≅ E.obj i := E.unit_eq ▸ ρ_ _
  change E.colorMultiplicity (E.obj i ⊗ E.obj E.unitColor) j = _
  rw [E.colorMultiplicity_eq_sum (R := Unit) (fun _ ↦ i) (fun _ ↦ e.hom) (fun _ ↦ e.inv)
    (by simpa only [Fintype.sum_unique] using e.hom_inv_id)]
  have hid : E.schurScalar i (𝟙 (E.obj i)) = 1 := by
    simpa only [one_smul] using E.schurScalar_smul_id i 1
  simp only [Fintype.sum_unique, e.inv_hom_id, hid, Matrix.one_apply]

/-- Closing the Hopf encircling operator after a tensor product diagonalizes fusion. -/
theorem fusionMatrix_mul_hopfLinkMatrix_apply (i j r : I) :
    (F.fusionMatrix i * F.hopfLinkMatrix) j r =
      F.hopfScalar (F.obj i) r * F.hopfLinkMatrix j r := by
  let E := F.toSemisimpleCategory
  have h := E.sum_dimensionVector_hopfLinkMatrix (F.obj i ⊗ F.obj j) r
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at h
  change ∑ k, E.dimensionVector (F.obj i ⊗ F.obj j) k * E.hopfLinkMatrix k r = _
  rw [h]
  change F.scalarTrace (monodromy (F.obj i ⊗ F.obj j) (F.obj r)) = _
  rw [F.scalarTrace_monodromy_comm, F.scalarTrace_monodromy_tensor,
    F.scalarTrace_monodromy_comm, F.hopfScalar_eq_mul_inv i r _ (F.isUnit_colorDim r).unit_spec,
    F.hopfScalar_eq_mul_inv j r _ (F.isUnit_colorDim r).unit_spec]
  change (F.hopfLinkMatrix j r * _) * F.hopfLinkMatrix i r = _
  ac_rfl

end ModularCategory

end Turaev94
