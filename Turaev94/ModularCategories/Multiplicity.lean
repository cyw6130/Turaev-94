/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Basic
public import TauCeti.LinearAlgebra.Trace.Projective

/-!
# Multiplicity modules and their dimensions

In Turaev (1994), II.4.2–4.5, a color resolution exhibits a module of morphisms
as a direct summand of a finite sum. Its dimension is the projective trace of
the identity over the ground ring.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

namespace TuraevColors

/-- The multiplicity module of color k in the tensor product of colors i and j (II.4.5). -/
abbrev MultiplicityModule (F : TuraevColors K C I) (i j k : I) := F.obj k ⟶ F.obj i ⊗ F.obj j

end TuraevColors

/-- Turaev's ground-ring dimension of a finite projective module (I.1.7.1, II.4.3). -/
noncomputable def moduleDim (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] [Module.Projective K M] : K :=
  LinearMap.projectiveTrace K M LinearMap.id

namespace SemisimpleCategory

variable (F : SemisimpleCategory K C I)

private theorem color_hom_finite_free (i j : I) :
    Module.Finite K (F.obj i ⟶ F.obj j) ∧ Module.Free K (F.obj i ⟶ F.obj j) := by
  by_cases h : i = j
  · subst j
    let e := (LinearEquiv.ofBijective (Algebra.linearMap K (End (F.obj i))) (F.schur i)).trans
      (End.linearEquiv (R := K))
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  · let := subsingleton_of_forall_eq 0 (F.hom_eq_zero i j h)
    exact ⟨inferInstance, inferInstance⟩

/-- A finite color resolution splits Hom(Vᵢ,X) off a finite free module (II.4.2.1). -/
theorem color_hom_finite_projective (i : I) (X : C) :
    Module.Finite K (F.obj i ⟶ X) ∧ Module.Projective K (F.obj i ⟶ X) := by
  classical
  obtain ⟨n, s, g, f, h⟩ := F.dominates X
  let M (r : Fin n) := F.obj i ⟶ F.obj (s r)
  let (r : Fin n) : Module.Finite K (M r) := (F.color_hom_finite_free i (s r)).1
  let (r : Fin n) : Module.Free K (M r) := (F.color_hom_finite_free i (s r)).2
  let incl := LinearMap.pi fun r ↦ Linear.rightComp K (F.obj i) (g r)
  let proj : (∀ r, M r) →ₗ[K] (F.obj i ⟶ X) :=
    ∑ r, (Linear.rightComp K (F.obj i) (f r)).comp (LinearMap.proj r)
  have leftInv (v : F.obj i ⟶ X) : proj (incl v) = v := by
    change (∑ r, (Linear.rightComp K (F.obj i) (f r)).comp (LinearMap.proj r)) (incl v) = v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, incl,
      LinearMap.pi_apply, Linear.rightComp_apply, Category.assoc]
    rw [← Preadditive.comp_sum, h, Category.comp_id]
  exact ⟨Module.Finite.of_surjective proj (Function.LeftInverse.surjective leftInv),
    Module.Projective.of_split incl proj (LinearMap.ext leftInv)⟩

include F in
/-- Hom(X,Y) is finite projective by color resolutions at both ends (II.4.2.1). -/
theorem hom_finite_projective (X Y : C) :
    Module.Finite K (X ⟶ Y) ∧ Module.Projective K (X ⟶ Y) := by
  classical
  obtain ⟨n, s, g, f, h⟩ := F.dominates X
  let M (r : Fin n) := F.obj (s r) ⟶ Y
  let (r : Fin n) : Module.Finite K (M r) := (F.color_hom_finite_projective (s r) Y).1
  let (r : Fin n) : Module.Projective K (M r) := (F.color_hom_finite_projective (s r) Y).2
  let : Module.Projective K (∀ r, M r) :=
    Module.Projective.of_equiv' (DirectSum.linearEquivFunOnFintype K (Fin n) M)
  let incl := LinearMap.pi fun r ↦ Linear.leftComp K Y (f r)
  let proj : (∀ r, M r) →ₗ[K] (X ⟶ Y) :=
    ∑ r, (Linear.leftComp K Y (g r)).comp (LinearMap.proj r)
  have leftInv (v : X ⟶ Y) : proj (incl v) = v := by
    change (∑ r, (Linear.leftComp K Y (g r)).comp (LinearMap.proj r)) (incl v) = v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, incl,
      LinearMap.pi_apply, Linear.leftComp_apply, ← Category.assoc]
    rw [← Preadditive.sum_comp, h, Category.id_comp]
  exact ⟨Module.Finite.of_surjective proj (Function.LeftInverse.surjective leftInv),
    Module.Projective.of_split incl proj (LinearMap.ext leftInv)⟩

/-- Only finitely many colors admit a nonzero morphism to X (II.4.2.1). -/
theorem finite_nontrivial_color_hom (X : C) : {i | Nontrivial (F.obj i ⟶ X)}.Finite := by
  obtain ⟨n, s, g, f, h⟩ := F.dominates X
  refine (Set.finite_range s).subset ?_
  intro i hi
  by_contra hmiss
  have hzero (v : F.obj i ⟶ X) : v = 0 := by
    calc
      v = v ≫ 𝟙 X := (Category.comp_id _).symm
      _ = ∑ r, (v ≫ g r) ≫ f r := by
        rw [← h, Preadditive.comp_sum]
        simp only [Category.assoc]
      _ = 0 := Finset.sum_eq_zero fun r _ ↦ by
        rw [F.hom_eq_zero i (s r) (fun e ↦ hmiss ⟨r, e.symm⟩) (v ≫ g r), Limits.zero_comp]
  exact (not_nontrivial_iff_subsingleton.mpr (subsingleton_of_forall_eq 0 hzero)) hi

/-- The scalar Dimᵢ(X) of II.4.3, evaluated on the finite projective Hom(Vᵢ,X). -/
noncomputable def colorMultiplicity (X : C) (i : I) : K :=
  letI := (F.color_hom_finite_projective i X).1
  letI := (F.color_hom_finite_projective i X).2
  moduleDim K (F.obj i ⟶ X)

/-- The dimensions Dimᵢ(X) have finite support even for an infinite color set. -/
theorem finite_support_colorMultiplicity (X : C) :
    (Function.support (F.colorMultiplicity X)).Finite := by
  refine (F.finite_nontrivial_color_hom X).subset ?_
  intro i hi
  by_contra h
  have : Subsingleton (F.obj i ⟶ X) := not_nontrivial_iff_subsingleton.mp h
  exact hi (LinearMap.projectiveTrace_eq_zero_of_subsingleton LinearMap.id)

/-- The finitely supported function i ↦ Dimᵢ(X). -/
noncomputable def dimensionVector (X : C) : I →₀ K :=
  Finsupp.ofSupportFinite (F.colorMultiplicity X) (F.finite_support_colorMultiplicity X)

@[simp]
theorem dimensionVector_apply (X : C) (i : I) :
    F.dimensionVector X i = F.colorMultiplicity X i := rfl

/-- The scalar multiplicity hₖⁱʲ of II.4.5.a. -/
noncomputable def multiplicity (i j k : I) : K :=
  F.colorMultiplicity (F.obj i ⊗ F.obj j) k

end SemisimpleCategory

end Turaev94
