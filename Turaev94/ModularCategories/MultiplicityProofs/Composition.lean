/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Turaev94.ModularCategories.MultiplicityProofs.Schur

/-!
# Composition through the simple colors
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

open scoped TensorProduct DirectSum

namespace SemisimpleCategory

variable (F : SemisimpleCategory K C I) {V W : C}

/-- A morphism between two colors can be moved from one tensor factor to the other. -/
private theorem lof_comp_tmul [DecidableEq I] (j k : I) (a : V ⟶ F.obj j)
    (m : F.obj j ⟶ F.obj k) (f : F.obj k ⟶ W) :
    DirectSum.lof K I (fun i ↦ (V ⟶ F.obj i) ⊗[K] (F.obj i ⟶ W)) k ((a ≫ m) ⊗ₜ[K] f) =
      DirectSum.lof K I _ j (a ⊗ₜ[K] (m ≫ f)) := by
  by_cases h : j = k
  · subst k
    obtain ⟨z, hz⟩ := (F.schurScalar j).symm.surjective m
    rw [F.schurScalar_symm_apply] at hz
    rw [← hz, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp,
      TensorProduct.smul_tmul]
  · rw [F.hom_eq_zero j k h m, Limits.comp_zero, Limits.zero_comp,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]

theorem bijective_comp_lift [DecidableEq I] (V W : C) :
    Function.Bijective (DirectSum.toModule K I (V ⟶ W) fun i ↦
      TensorProduct.lift (Linear.comp (S := K) V (F.obj i) W)) := by
  classical
  obtain ⟨n, s, g, f, h⟩ := F.dominates W
  let T (i : I) := (V ⟶ F.obj i) ⊗[K] (F.obj i ⟶ W)
  let comp := DirectSum.toModule K I (V ⟶ W) fun i ↦
    TensorProduct.lift (Linear.comp (S := K) V (F.obj i) W)
  let cut : (V ⟶ W) →ₗ[K] ⨁ i, T i := ∑ r, DirectSum.lof K I T (s r) ∘ₗ
    (TensorProduct.mk K _ _).flip (f r) ∘ₗ Linear.rightComp K V (g r)
  have cut_apply (x : V ⟶ W) :
      cut x = ∑ r, DirectSum.lof K I T (s r) ((x ≫ g r) ⊗ₜ[K] f r) := by
    simp only [cut, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      Linear.rightComp_apply, TensorProduct.mk_apply]
  have comp_apply (i : I) (a : V ⟶ F.obj i) (b : F.obj i ⟶ W) :
      comp (DirectSum.lof K I T i (a ⊗ₜ[K] b)) = a ≫ b := by
    dsimp only [comp, T]
    rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
    rfl
  have hcut : cut ∘ₗ comp = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro j
    apply TensorProduct.ext'
    intro a b
    change cut (comp (DirectSum.lof K I T j (a ⊗ₜ[K] b))) = _
    rw [comp_apply, cut_apply]
    dsimp only [T, LinearMap.comp_apply, LinearMap.id_apply]
    simp_rw [Category.assoc a, F.lof_comp_tmul j _ a]
    rw [← map_sum, ← TensorProduct.tmul_sum]
    simp only [Category.assoc, ← Preadditive.comp_sum, h, Category.comp_id]
  refine ⟨(fun x y e ↦ ?_), fun x ↦ ⟨cut x, ?_⟩⟩
  · exact (LinearMap.congr_fun hcut x).symm.trans
      ((congrArg cut e).trans (LinearMap.congr_fun hcut y))
  · change comp (cut x) = x
    rw [cut_apply, map_sum]
    simp only [comp_apply, Category.assoc, ← Preadditive.comp_sum, h, Category.comp_id]

/-- Turaev II.4.2.2. Composition identifies the direct sum of the colorwise tensor
products with the full module of morphisms. -/
noncomputable def compositionEquiv (V W : C) :
    (⨁ i, (V ⟶ F.obj i) ⊗[K] (F.obj i ⟶ W)) ≃ₗ[K] (V ⟶ W) := by
  classical
  exact LinearEquiv.ofBijective _ (F.bijective_comp_lift V W)

@[simp]
theorem compositionEquiv_lof_tmul [d : DecidableEq I] (i : I) (a : V ⟶ F.obj i) (b : F.obj i ⟶ W) :
    F.compositionEquiv V W (DirectSum.lof K I _ i (a ⊗ₜ[K] b)) = a ≫ b := by
  cases Subsingleton.elim d (Classical.decEq I)
  unfold compositionEquiv
  rw [LinearEquiv.ofBijective_apply]
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

end SemisimpleCategory

end Turaev94
