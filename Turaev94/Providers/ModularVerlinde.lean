/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Multiplicity
import Turaev94.ModularCategories.ModularProofs.Orthogonality

/-!
# The modular multiplicity formula of Turaev II.4.5.2
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

namespace Providers.ModularVerlinde

/-- The three-color modular multiplicity formula of Turaev II.4.5.2. -/
theorem result [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) :
    ∃ (G : Kˣ) (d : I → Kˣ), G.val = F.globalDimension ∧ (∀ r, (d r).val = F.colorDim r) ∧
      ∀ i j k, let M := F.MultiplicityModule i j k
        ∃ (_ : Module.Finite K M) (_ : Module.Projective K M),
          moduleDim K M = G.inv * ∑ r,
            (d r).inv * F.hopfLinkMatrix i r * F.hopfLinkMatrix j r *
              F.hopfLinkMatrix (F.dual k) r := by
  let G := F.isUnit_globalDimension.unit
  let d (r : I) := (F.isUnit_colorDim r).unit
  refine ⟨G, d, F.isUnit_globalDimension.unit_spec, fun r ↦ (F.isUnit_colorDim r).unit_spec, ?_⟩
  intro i j k
  obtain ⟨hfin, hproj⟩ := F.toSemisimpleCategory.color_hom_finite_projective k (F.obj i ⊗ F.obj j)
  refine ⟨hfin, hproj, ?_⟩
  nontriviality K
  change F.fusionMatrix i j k = _
  have e : F.fusionMatrix i * F.hopfLinkMatrix ^ 2 =
      F.fusionMatrix i * (F.globalDimension • F.dualityMatrix) := by rw [F.hopfLinkMatrix_sq]
  rw [sq, ← Matrix.mul_assoc, Matrix.mul_smul] at e
  have h := congrArg (fun M : Matrix I I K ↦ M j (F.dual k)) e
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply] at h
  have he (r : I) : F.dual r = F.dual k ↔ r = k :=
    (Function.Involutive.injective F.dual_dual).eq_iff
  simp only [TuraevColors.dualityMatrix, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_eq_mul, F.fusionMatrix_mul_hopfLinkMatrix_apply] at h
  calc
    _ = G.inv * (F.globalDimension * F.fusionMatrix i j k) := by
      rw [← F.isUnit_globalDimension.unit_spec, ← mul_assoc, G.inv_val, one_mul]
    _ = _ := by
      rw [← h]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [F.hopfScalar_eq_mul_inv i r (d r) (F.isUnit_colorDim r).unit_spec,
        F.hopfLinkMatrix_symm r (F.dual k)]
      ring

end Providers.ModularVerlinde

end Turaev94
