/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.RepProofs.Negligibility

/-!
# Tensor products and duals of quasidominated representations
-/

@[expose] public section

namespace Turaev94.ModularHopfAlgebra

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open FiniteProjectiveRep
open scoped TensorProduct

variable {K A I : Type*} [CommRing K] [Ring A] [HopfAlgebra K A] [Fintype I] [DecidableEq I]
  {H : RibbonHopfAlgebra K A} (D : ModularHopfAlgebra H I)

variable [BraidedCategory (FiniteProjectiveRep K A)] [RigidCategory (FiniteProjectiveRep K A)]
  [BalancedCategory (FiniteProjectiveRep K A)] [RibbonCategory (FiniteProjectiveRep K A)]
  (htr : ∀ (X : FiniteProjectiveRep K A) (f : X ⟶ X),
    ribbonTrace f = H.quantumTrace f.hom.hom • 𝟙 (𝟙_ (FiniteProjectiveRep K A)))

include htr in
theorem tensor_colors_quasidominated (i j : I) :
    QuasidominatedBy D.obj (D.obj i ⊗ D.obj j) := by
  classical
  obtain ⟨n, s, Z, hZ, ⟨e⟩⟩ := D.decompose i j
  let X := D.obj i ⊗ D.obj j
  let V (r : Fin n) := (D.obj (s r)).carrier
  let E : X ≃ₗ[A] ((r : Fin n) → V r) × Z := e
  let p := LinearMap.fst A ((r : Fin n) → V r) Z ∘ₗ E.toLinearMap
  let q := E.symm.toLinearMap ∘ₗ LinearMap.inl A ((r : Fin n) → V r) Z
  let g (r : Fin n) := LinearMap.proj r ∘ₗ p
  let f (r : Fin n) := q ∘ₗ LinearMap.single A V r
  let pZ : X →ₗ[A] Z := LinearMap.snd A _ _ ∘ₗ E.toLinearMap
  let qZ : Z →ₗ[A] X := E.symm.toLinearMap ∘ₗ LinearMap.inr A _ _
  have hres : LinearMap.id - ∑ r, f r ∘ₗ g r = qZ ∘ₗ pZ := by
    ext x
    apply E.injective
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      pZ, qZ, g, f, p, q, LinearEquiv.coe_coe, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.proj_apply, LinearMap.inl_apply, LinearMap.inr_apply, map_sub, map_sum,
      LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.fst_sum, LinearMap.single_apply, Finset.univ_sum_single, sub_self]
    · simp only [Prod.snd_sub, Prod.snd_sum, Finset.sum_const_zero, sub_zero]
  refine ⟨n, s, fun r => ofHom (g r), fun r => ofHom (f r), ?_⟩
  let J := negligibleIdeal (FiniteProjectiveRep K A)
  have hz : (𝟙 Z) ∈ J.hom Z Z := by
    apply (isNegligibleMorphism_iff htr _).mpr
    intro h
    exact hZ _
  have hb := J.comp_mem_right (ofHom (Y := X) qZ) (J.comp_mem_left (ofHom (X := X) pZ) hz)
  rw [Category.comp_id] at hb
  have he := congrArg (intertwinerEquiv X X) hres
  rw [map_sub, map_sum] at he
  exact he.symm ▸ hb

include htr in
theorem quasidominated_isMonoidal : D.quasidominatedObjects.IsMonoidal where
  prop_unit := by
    change D.Quasidominates (FiniteProjectiveRep.trivial K A)
    rw [← D.unit_eq]
    exact (D.color D.unitColor).property
  prop_tensor X Y hx hy := by
    let π := toMonoidalQuotient (negligibleMonoidalIdeal (FiniteProjectiveRep K A))
    refine (D.quasidominates_iff htr _).mpr (quasidominatedBy_iff_dominatedBy.mpr ?_)
    exact DominatedBy.tensor (V := π.obj ∘ D.obj)
      (quasidominatedBy_iff_dominatedBy.mp ((D.quasidominates_iff htr _).mp hx))
      (quasidominatedBy_iff_dominatedBy.mp ((D.quasidominates_iff htr _).mp hy))
      (fun i j => quasidominatedBy_iff_dominatedBy.mp (D.tensor_colors_quasidominated htr i j))

include htr in
theorem quasidominates_rightDual
    (hd : ∀ i, ∃ j, Nonempty (D.obj j ≅ (D.obj i)ᘁ)) {X : FiniteProjectiveRep K A}
    (hX : D.Quasidominates X) : D.Quasidominates Xᘁ := by
  let π := toMonoidalQuotient (negligibleMonoidalIdeal (FiniteProjectiveRep K A))
  refine (D.quasidominates_iff htr _).mpr (quasidominatedBy_iff_dominatedBy.mpr ?_)
  apply DominatedBy.rightDual (V := π.obj ∘ D.obj)
    (quasidominatedBy_iff_dominatedBy.mp ((D.quasidominates_iff htr X).mp hX))
  intro i
  obtain ⟨j, ⟨e⟩⟩ := hd i
  exact ⟨j, ⟨π.mapIso e⟩⟩

end Turaev94.ModularHopfAlgebra
