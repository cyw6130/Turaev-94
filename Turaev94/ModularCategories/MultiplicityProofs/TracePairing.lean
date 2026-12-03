/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import Turaev94.ModularCategories.MultiplicityProofs.Schur

/-!
# Perfectness of the trace pairing and invertibility of simple dimensions
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

namespace SemisimpleCategory

variable (F : SemisimpleCategory K C I)

/-- Composition at a scalar color identifies the two opposing Hom modules as duals. -/
noncomputable def schurPairingEquiv (k : I) (Z : C) :
    (F.obj k ⟶ Z) ≃ₗ[K] Module.Dual K (Z ⟶ F.obj k) := by
  classical
  let pair (x : F.obj k ⟶ Z) := (F.schurScalar k).toLinearMap ∘ₗ Linear.leftComp K _ x
  let w : (F.obj k ⟶ Z) →ₗ[K] Module.Dual K (Z ⟶ F.obj k) := {
    toFun := pair
    map_add' x x' := by ext y; simp [pair, Preadditive.add_comp]
    map_smul' c x := by ext y; simp [pair, Linear.smul_comp] }
  refine LinearEquiv.ofBijective w ?_
  obtain ⟨n, s, g, f, h⟩ := F.dominates Z
  choose a b ha hb _ using fun r ↦ F.exists_schur_components k (s r) (f r) (g r)
  let inv (l : Module.Dual K (Z ⟶ F.obj k)) := ∑ r, l (b r) • a r
  refine ⟨Function.LeftInverse.injective (g := inv) ?_,
    Function.RightInverse.surjective (g := inv) ?_⟩
  · intro x
    change ∑ r, F.schurScalar k (x ≫ b r) • a r = x
    simp only [ha, ← Preadditive.comp_sum, h, Category.comp_id]
  · intro l
    ext y
    change F.schurScalar k ((∑ r, l (b r) • a r) ≫ y) = l y
    simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul]
    conv_lhs => enter [2, r]; rw [mul_comm, ← smul_eq_mul, ← l.map_smul, hb]
    simp only [← map_sum, ← Category.assoc, ← Preadditive.sum_comp, h, Category.id_comp]

@[simp]
theorem schurPairingEquiv_apply (k : I) {Z : C} (x : F.obj k ⟶ Z) (y : Z ⟶ F.obj k) :
    F.schurPairingEquiv k Z x y = F.schurScalar k (x ≫ y) := rfl

theorem exists_unit_pairing (Z : C) :
    ∃ e : (𝟙_ C ⟶ Z) ≃ₗ[K] Module.Dual K (Z ⟶ 𝟙_ C),
      ∀ x y, e x y = F.scalarTrace (x ≫ y) := by
  rw [← F.unit_eq]
  refine ⟨F.schurPairingEquiv _ _, fun x y ↦ ?_⟩
  rw [schurPairingEquiv_apply, F.scalarTrace_eq_schurScalar_mul, F.colorDim_unitColor, mul_one]

end SemisimpleCategory

/-- Bend the source into an outgoing dual strand using the right cup. -/
noncomputable def traceCupEquiv (A B : C) :
    (A ⟶ B) ≃ₗ[K] (𝟙_ C ⟶ B ⊗ Aᘁ) :=
  (Linear.homCongr K (λ_ A).symm (Iso.refl B)).trans
    (tensorRightHomLinearEquiv K _ A Aᘁ B)

/-- Bend the target into an incoming dual strand using the pivotal cap. -/
noncomputable def traceCapEquiv (A B : C) :
    (B ⟶ A) ≃ₗ[K] (B ⊗ Aᘁ ⟶ 𝟙_ C) :=
  letI := pivotalExactPairing A
  (Linear.homCongr K (Iso.refl B) (λ_ A).symm).trans
    (tensorRightHomLinearEquiv K B Aᘁ A _).symm

theorem traceCupEquiv_comp_traceCapEquiv {A B : C} (x : A ⟶ B) (y : B ⟶ A) :
    traceCupEquiv (K := K) A B x ≫ traceCapEquiv (K := K) A B y = ribbonTrace (x ≫ y) := by
  rw [ribbonTrace, trace_eq_rightTrace, rightTrace_def]
  simp only [traceCupEquiv, traceCapEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.symm_inv, Iso.refl_hom, Category.comp_id, Iso.refl_inv, Category.id_comp, Iso.symm_hom,
    tensorRightHomLinearEquiv_apply, tensorRightHomLinearEquiv_symm_apply, tensorRightHomEquiv,
    Equiv.coe_fn_mk, Equiv.symm_mk]
  monoidal

namespace SemisimpleCategory

variable (F : SemisimpleCategory K C I)

/-- Both adjoints to the trace pairing are isomorphisms (II.4.2.3), by cyclicity. -/
noncomputable def tracePairingEquiv (A B : C) : (A ⟶ B) ≃ₗ[K] Module.Dual K (B ⟶ A) :=
  ((traceCupEquiv A B).trans (F.exists_unit_pairing (B ⊗ Aᘁ)).choose).trans
    (traceCapEquiv A B).dualMap

theorem tracePairingEquiv_apply {A B : C} (x : A ⟶ B) (y : B ⟶ A) :
    F.tracePairingEquiv A B x y = F.scalarTrace (x ≫ y) := by
  rw [tracePairingEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.trans_apply, (F.exists_unit_pairing _).choose_spec]
  unfold TuraevColors.scalarTrace
  rw [ribbonTrace, TauCeti.trace_unit, traceCupEquiv_comp_traceCapEquiv]

/-- Turaev II.4.2.4 applies to every object whose endomorphisms are scalars. -/
theorem isUnit_scalarTrace_id_of_schur (X : C) (h : Function.Bijective (algebraMap K (End X))) :
    IsUnit (F.scalarTrace (𝟙 X)) := by
  let e := (LinearEquiv.ofBijective (Algebra.linearMap K (End X)) h).trans End.linearEquiv
  obtain ⟨x, hx⟩ := (F.tracePairingEquiv X X).surjective e.symm.toLinearMap
  obtain ⟨z, rfl⟩ := e.surjective x
  have hz := LinearMap.congr_fun hx (e 1)
  rw [F.tracePairingEquiv_apply] at hz
  change F.scalarTrace ((z • 𝟙 X) ≫ ((1 : K) • 𝟙 X)) = e.symm (e 1) at hz
  rw [one_smul, Category.comp_id, F.scalarTrace_smul, e.symm_apply_apply] at hz
  exact .of_mul_eq_one z ((mul_comm _ _).trans hz)

theorem isUnit_colorDim (r : I) : IsUnit (F.colorDim r) :=
  F.isUnit_scalarTrace_id_of_schur (F.obj r) (F.schur r)

end SemisimpleCategory

end Turaev94
