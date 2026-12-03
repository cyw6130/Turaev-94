/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Multiplicity
public import Turaev94.ModularCategories.MultiplicityProofs.Schur

/-!
# Multiplicity from the diagonal of a color resolution
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

namespace SemisimpleCategory

variable (F : SemisimpleCategory K C I)

/-- Turaev II.4.4.b. Read the projective trace on a free module indexed by the resolution. -/
theorem colorMultiplicity_eq_sum {R : Type*} [Fintype R] [DecidableEq I] {X : C}
    (s : R → I) (g : ∀ r, X ⟶ F.obj (s r)) (f : ∀ r, F.obj (s r) ⟶ X)
    (h : ∑ r, g r ≫ f r = 𝟙 X) (k : I) :
    F.colorMultiplicity X k = ∑ r, if s r = k then F.schurScalar (s r) (f r ≫ g r) else 0 := by
  classical
  let M := F.obj k ⟶ X
  let : Module.Finite K M := (F.color_hom_finite_projective k X).1
  let : Module.Projective K M := (F.color_hom_finite_projective k X).2
  choose b a hcomp _ hdiag using fun r ↦ F.exists_schur_components k (s r) (f r) (g r)
  let p (r : R) := (F.schurScalar k).toLinearMap ∘ₗ Linear.rightComp K _ (a r)
  let incl : M →ₗ[K] (R → K) := LinearMap.pi p
  let proj : (R → K) →ₗ[K] M := ∑ r, (LinearMap.proj r).smulRight (b r)
  have hproj (v : R → K) : proj v = ∑ r, v r • b r := by
    simp only [proj, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  have hid : proj ∘ₗ incl = LinearMap.id := by
    ext v
    change proj (incl v) = v
    rw [hproj]
    change ∑ r, F.schurScalar k (v ≫ a r) • b r = v
    simp only [hcomp, ← Preadditive.comp_sum, h, Category.comp_id]
  change LinearMap.projectiveTrace K M LinearMap.id = _
  rw [← hid, LinearMap.projectiveTrace_cyclic, LinearMap.projectiveTrace_eq_trace,
    LinearMap.trace_eq_matrix_trace K (Pi.basisFun K R)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearMap.comp_apply,
    Pi.basisFun_apply, hproj]
  change p r (∑ i, (Pi.single r 1 : R → K) i • b i) = _
  simpa only [p, LinearMap.comp_apply, Linear.rightComp_apply, LinearEquiv.coe_coe,
    Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using hdiag r

/-- With prescribed diagonal scalars, only terms of label k contribute (II.4.4.b). -/
theorem colorMultiplicity_eq_sum_filter {R : Type*} [Fintype R] [DecidableEq I] {X : C}
    (s : R → I) (g : ∀ r, X ⟶ F.obj (s r)) (f : ∀ r, F.obj (s r) ⟶ X)
    (h : ∑ r, g r ≫ f r = 𝟙 X) (z : R → K) (hz : ∀ r, f r ≫ g r = z r • 𝟙 _) (k : I) :
    F.colorMultiplicity X k = ∑ r ∈ Finset.univ.filter (fun r ↦ s r = k), z r := by
  rw [F.colorMultiplicity_eq_sum s g f h, Finset.sum_filter]
  simp only [hz, F.schurScalar_smul_id]

/-- The dimension vector of an object, collected by label from any finite resolution. -/
theorem dimensionVector_eq_sum_single {R : Type*} [Fintype R] {X : C}
    (s : R → I) (g : ∀ r, X ⟶ F.obj (s r)) (f : ∀ r, F.obj (s r) ⟶ X)
    (h : ∑ r, g r ≫ f r = 𝟙 X) :
    F.dimensionVector X = ∑ r, Finsupp.single (s r) (F.schurScalar (s r) (f r ≫ g r)) := by
  classical
  ext k
  rw [F.dimensionVector_apply, F.colorMultiplicity_eq_sum s g f h]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]

end SemisimpleCategory

end Turaev94
