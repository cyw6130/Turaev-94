/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.MultiplicityProofs.HopfOperator
public import Turaev94.ModularCategories.MultiplicityProofs.ModularSchur
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# The open Kirby-color handle-slide identity

Resolve the identity on each cable Vⱼ ⊗ X through the simples Vₖ. Bending
the two resolution coupons around the moving strand X and weighting by the
dimension of Vⱼ gives the dimension of Vₖ times the identity on Vₖ ⊗ Xᘁ.
Thus either side may be composed with an arbitrary exterior morphism.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C]
  [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- Turn the right input of a cable coupon into an outgoing dual strand. -/
noncomputable def cableCupEquiv (K : Type*) [CommRing K] [Linear K C] [MonoidalLinear K C] (A X B : C) :
    (A ⊗ X ⟶ B) ≃ₗ[K] (A ⟶ B ⊗ Xᘁ) :=
  tensorRightHomLinearEquiv K A X Xᘁ B

/-- Turn the right output of a cable coupon into an incoming dual strand. -/
noncomputable def cableCapEquiv (K : Type*) [CommRing K] [Linear K C] [MonoidalLinear K C] (A X B : C) :
    (B ⟶ A ⊗ X) ≃ₗ[K] (B ⊗ Xᘁ ⟶ A) :=
  letI := pivotalExactPairing X
  (tensorRightHomLinearEquiv K B Xᘁ X A).symm

omit [RibbonCategory C] in
private theorem cup_comp_cap {A X B : C} (g : A ⊗ X ⟶ B) (f : B ⟶ A ⊗ X) :
    cableCupEquiv K A X B g ≫ cableCapEquiv K A X B f = partialTraceRight X (g ≫ f) := by
  simp only [cableCupEquiv,cableCapEquiv,tensorRightHomLinearEquiv_apply,
    tensorRightHomLinearEquiv_symm_apply,tensorRightHomEquiv,Equiv.coe_fn_mk,Equiv.symm_mk,
    partialTraceRight,comp_whiskerRight,Category.assoc]

namespace ModularCategory

variable [Fintype I] [DecidableEq I] (F : ModularCategory K C I)

/-- Domination gives simultaneous resolutions of the cable identities, with
summands grouped by their simple-color labels over the ground ring. -/
theorem exists_cable_resolution (X : C) :
    ∃ (n : I → I → ℕ) (g : ∀ j k, Fin (n j k) → (F.obj j ⊗ X ⟶ F.obj k))
      (f : ∀ j k, Fin (n j k) → (F.obj k ⟶ F.obj j ⊗ X)),
      ∀ j, ∑ k, ∑ r, g j k r ≫ f j k r = 𝟙 (F.obj j ⊗ X) := by
  classical
  choose n s g f res using fun j ↦ F.dominates (F.obj j ⊗ X)
  let proj (j k : I) (r : Fin (n j)) : F.obj j ⊗ X ⟶ F.obj k :=
    if e : s j r = k then (g j r) ≫ eqToHom (congrArg F.obj e) else 0
  let incl (j k : I) (r : Fin (n j)) : F.obj k ⟶ F.obj j ⊗ X :=
    if e : s j r = k then eqToHom (congrArg F.obj e.symm) ≫ f j r else 0
  refine ⟨fun j _ ↦ n j,proj,incl,fun j ↦ ?_⟩
  rw [Finset.sum_comm,← res]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single (s j r)]
  · simp [proj,incl]
  · intro k _ ne
    simp [proj,Ne.symm ne]
  · simp

/-- The dimension-weighted sum of the bent resolution coupons is an equality
of open operators, for any moving object and any resolution of its cables. -/
theorem sum_colorDim_cableCap_comp_cableCup (X : C) (n : I → I → ℕ)
    (g : ∀ j k, Fin (n j k) → (F.obj j ⊗ X ⟶ F.obj k))
    (f : ∀ j k, Fin (n j k) → (F.obj k ⟶ F.obj j ⊗ X))
    (res : ∀ j, ∑ k, ∑ r, g j k r ≫ f j k r = 𝟙 (F.obj j ⊗ X)) (k : I) :
    ∑ j, F.colorDim j • ∑ r,
        cableCapEquiv K (F.obj j) X (F.obj k) (f j k r) ≫
          cableCupEquiv K (F.obj j) X (F.obj k) (g j k r) =
      F.colorDim k • 𝟙 (F.obj k ⊗ Xᘁ) := by
  classical
  let cup (j : I) := cableCupEquiv K (F.obj j) X (F.obj k)
  let cap (j : I) := cableCapEquiv K (F.obj j) X (F.obj k)
  let S := ∑ j, F.colorDim j • ∑ r, cap j (f j k r) ≫ cup j (g j k r)
  change S = _
  have test (i : I) (u : F.obj i ⟶ F.obj k ⊗ Xᘁ) : u ≫ S = F.colorDim k • u := by
    let a := (cup i).symm u
    have bind (r : Fin (n i k)) :
        F.colorDim i • (u ≫ cap i (f i k r) ≫ cup i (g i k r)) =
          F.colorDim k • cup i ((g i k r ≫ f i k r) ≫ a) := by
      let v := u ≫ cap i (f i k r)
      let z := f i k r ≫ a
      have closure : F.scalarTrace v = F.scalarTrace z := by
        have eu : cup i a = u := (cup i).apply_symm_apply u
        change F.scalarTrace (u ≫ cap i (f i k r)) = _
        rw [← eu,cup_comp_cap,F.scalarTrace_partialTraceRight,F.scalarTrace_comp_comm]
      have weighted : F.colorDim i * F.schurScalar i v = F.colorDim k * F.schurScalar k z := by
        rw [mul_comm (F.colorDim i),mul_comm (F.colorDim k)]
        simpa only [F.scalarTrace_eq_schurScalar_mul] using closure
      change F.colorDim i • (u ≫ cap i (f i k r) ≫ cup i (g i k r)) =
        F.colorDim k • cup i ((g i k r ≫ f i k r) ≫ a)
      rw [← Category.assoc,Category.assoc (g i k r)]
      change F.colorDim i • (v ≫ cup i (g i k r)) =
        F.colorDim k • cup i (g i k r ≫ z)
      conv_lhs => rw [← F.schurScalar_smul_id_eq_self i v]
      conv_rhs => rw [← F.schurScalar_smul_id_eq_self k z]
      simp only [Linear.smul_comp,Category.id_comp,Linear.comp_smul,Category.comp_id,
        map_smul,smul_smul,weighted]
    have project : ∑ r, (g i k r ≫ f i k r) ≫ a = a := by
      have e : ∑ l, ∑ r, (g i l r ≫ f i l r) ≫ a = a := by
        simp only [← Preadditive.sum_comp,res,Category.id_comp]
      rw [Finset.sum_eq_single k] at e
      · exact e
      · intro l _ ne
        apply Finset.sum_eq_zero
        intro r _
        rw [Category.assoc,F.hom_eq_zero ne (f i l r ≫ a),Limits.comp_zero]
      · simp
    change u ≫ (∑ j, F.colorDim j • ∑ r, cap j (f j k r) ≫ cup j (g j k r)) = _
    simp only [Preadditive.comp_sum,Linear.comp_smul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.smul_sum]
      simp only [bind,← Finset.smul_sum,← map_sum,project,LinearEquiv.apply_symm_apply,a]
    · intro j _ ne
      have van (r : Fin (n j k)) : u ≫ cap j (f j k r) = 0 :=
        F.hom_eq_zero (Ne.symm ne) _
      simp only [← Category.assoc,van,Limits.zero_comp,Finset.sum_const_zero,smul_zero]
    · simp
  obtain ⟨N,s,p,q,id⟩ := F.dominates (F.obj k ⊗ Xᘁ)
  calc
    S = (∑ r, p r ≫ q r) ≫ S := by rw [id,Category.id_comp]
    _ = ∑ r, F.colorDim k • (p r ≫ q r) := by
      simp only [Preadditive.sum_comp,Category.assoc,test,Linear.comp_smul]
    _ = _ := by rw [← Finset.smul_sum,id]

/-- Closing the open handle-slide identity against any linear exterior and
summing the remaining simple color preserves the scalar Kirby evaluation. -/
theorem sum_colorDim_cableResolution_in_context (X : C) (n : I → I → ℕ)
    (g : ∀ j k, Fin (n j k) → (F.obj j ⊗ X ⟶ F.obj k))
    (f : ∀ j k, Fin (n j k) → (F.obj k ⟶ F.obj j ⊗ X))
    (res : ∀ j, ∑ k, ∑ r, g j k r ≫ f j k r = 𝟙 (F.obj j ⊗ X))
    (close : ∀ k, (F.obj k ⊗ Xᘁ ⟶ F.obj k ⊗ Xᘁ) →ₗ[K] K) :
    ∑ j, F.colorDim j * ∑ k, ∑ r, close k
        (cableCapEquiv K (F.obj j) X (F.obj k) (f j k r) ≫
          cableCupEquiv K (F.obj j) X (F.obj k) (g j k r)) =
      ∑ k, F.colorDim k * close k (𝟙 (F.obj k ⊗ Xᘁ)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have eq := congrArg (close k) (F.sum_colorDim_cableCap_comp_cableCup X n g f res k)
  simpa only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum] using eq

end ModularCategory
end Turaev94
