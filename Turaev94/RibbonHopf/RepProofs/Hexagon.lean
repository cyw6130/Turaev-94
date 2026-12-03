/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.RepProofs.Crossing
public import Turaev94.RibbonCategories.Basic

/-!
# The hexagons from the two coproduct identities
-/

@[expose] public section

namespace Turaev94.FiniteProjectiveRep

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

noncomputable section

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

variable (X Y Z : FiniteProjectiveRep K A)

/-- Evaluate the two tensor legs on a fixed pair of vectors. -/
def pairAt (x : X) (y : Y) : A ⊗[K] A →ₗ[K] Tensor K A X Y :=
  (tensorEquiv K A X Y).symm.toLinearMap ∘ₗ TensorProduct.map
    ((LinearMap.toSpanSingleton A X x).restrictScalars K)
    ((LinearMap.toSpanSingleton A Y y).restrictScalars K)

@[simp] theorem pairAt_tmul (x : X) (y : Y) (a b : A) :
    pairAt X Y x y (a ⊗ₜ[K] b) = tmul K A (a • x) (b • y) := by simp [pairAt]

@[simp] theorem pairAt_comul (x : X) (y : Y) (a : A) :
    pairAt X Y x y (Coalgebra.comul a) = a • tmul K A x y := by
  apply (tensorEquiv K A X Y).injective
  simp only [tensorEquiv_smul, tensorEquiv_tmul, tensorAction_apply]
  generalize Coalgebra.comul (R := K) a = t
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]

private def forwardLegs (x : X) (y : Y) (z : Z) :
    A ⊗[K] (A ⊗[K] A) →ₗ[K] Tensor K A Y (Tensor K A Z X) :=
  ((assoc K A Y Z X).toLinearMap.restrictScalars K) ∘ₗ
    (tensorEquiv K A (Tensor K A Y Z) X).symm.toLinearMap ∘ₗ
    (TensorProduct.comm K X (Tensor K A Y Z)).toLinearMap ∘ₗ
    TensorProduct.map ((LinearMap.toSpanSingleton A X x).restrictScalars K) (pairAt Y Z y z)

private def reverseLegs (x : X) (y : Y) (z : Z) :
    (A ⊗[K] A) ⊗[K] A →ₗ[K] Tensor K A (Tensor K A Z X) Y :=
  ((assoc K A Z X Y).symm.toLinearMap.restrictScalars K) ∘ₗ
    (tensorEquiv K A Z (Tensor K A X Y)).symm.toLinearMap ∘ₗ
    (TensorProduct.comm K (Tensor K A X Y) Z).toLinearMap ∘ₗ
    TensorProduct.map (pairAt X Y x y) ((LinearMap.toSpanSingleton A Z z).restrictScalars K)

variable (Q : QuasitriangularHopfAlgebra K A)

private theorem hexagon_forward_tmul (x : X) (y : Y) (z : Z) :
    assoc K A Y Z X (crossing Q X (Y ⊗ Z) (tmul K A x (tmul K A y z))) =
      tensorMap K A LinearMap.id (crossing Q X Z).toLinearMap
        (assoc K A Y X Z (tensorMap K A (crossing Q X Y).toLinearMap LinearMap.id
          (tmul K A (tmul K A x y) z))) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.val
  have h := congrArg (forwardLegs X Y Z x y z) (Q.sum_comul_right_rMatrix hs)
  simp [forwardLegs, mul_smul] at h
  erw [crossing_tmul_sum Q X (Y ⊗ Z) hs x (tmul K A y z)]
  simp only [crossing_tmul_sum Q _ _ hs, map_sum, tensorMap_tmul, LinearEquiv.coe_coe,
    LinearMap.id_apply, sum_tmul, assoc_tmul, tmul_sum]
  rw [Finset.sum_comm]
  erw [map_sum]
  exact h

private theorem hexagon_reverse_tmul (x : X) (y : Y) (z : Z) :
    (assoc K A Z X Y).symm (crossing Q (X ⊗ Y) Z (tmul K A (tmul K A x y) z)) =
      tensorMap K A (crossing Q X Z).toLinearMap LinearMap.id
        ((assoc K A X Z Y).symm (tensorMap K A LinearMap.id (crossing Q Y Z).toLinearMap
          (tmul K A x (tmul K A y z)))) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.val
  have h := congrArg (reverseLegs X Y Z x y z) (Q.sum_comul_left_rMatrix hs)
  simp [reverseLegs, mul_smul] at h
  erw [crossing_tmul_sum Q (X ⊗ Y) Z hs (tmul K A x y) z]
  simp only [crossing_tmul_sum Q _ _ hs, map_sum, tensorMap_tmul, LinearEquiv.coe_coe,
    LinearMap.id_apply, tmul_sum, assoc_symm_tmul, sum_tmul]
  rw [Finset.sum_comm]
  erw [map_sum]
  exact h

private theorem tensor_left_ext {X Y Z W : FiniteProjectiveRep K A} {f g : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ (x : X) (y : Y) (z : Z), f.hom.hom (tmul K A (tmul K A x y) z) =
      g.hom.hom (tmul K A (tmul K A x y) z)) : f = g := by
  apply tensor_hom_ext
  intro w z
  change Tensor K A X Y at w
  induction w using Tensor.inductionOn with
  | htmul x y => exact h x y z
  | hadd u v hu hv =>
    erw [BialgebraModule.add_tmul K A u v z, map_add, map_add]
    exact congrArg₂ (· + ·) hu hv

private theorem tensor_right_ext {X Y Z W : FiniteProjectiveRep K A} {f g : X ⊗ (Y ⊗ Z) ⟶ W}
    (h : ∀ (x : X) (y : Y) (z : Z), f.hom.hom (tmul K A x (tmul K A y z)) =
      g.hom.hom (tmul K A x (tmul K A y z))) : f = g := by
  apply tensor_hom_ext
  intro x w
  change Tensor K A Y Z at w
  induction w using Tensor.inductionOn with
  | htmul y z => exact h x y z
  | hadd u v hu hv =>
    erw [BialgebraModule.tmul_add K A x u v, map_add, map_add]
    exact congrArg₂ (· + ·) hu hv

/-- The two universal coproduct identities give the two braided hexagons. -/
@[instance_reducible] def braidedCategory : BraidedCategory (FiniteProjectiveRep K A) where
  braiding := crossingIso Q
  braiding_naturality_right X {Y Z} f := by
    apply tensor_hom_ext
    intro x y
    change crossing Q X Z (tensorMap K A LinearMap.id f.hom.hom (tmul K A x y)) =
      tensorMap K A f.hom.hom LinearMap.id (crossing Q X Y (tmul K A x y))
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.val
    simp [crossing_tmul_sum Q _ _ hs]
  braiding_naturality_left {X Y} f Z := by
    apply tensor_hom_ext
    intro x z
    change crossing Q Y Z (tensorMap K A f.hom.hom LinearMap.id (tmul K A x z)) =
      tensorMap K A LinearMap.id f.hom.hom (crossing Q X Z (tmul K A x z))
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset Q.rMatrix.val
    simp [crossing_tmul_sum Q _ _ hs]
  hexagon_forward X Y Z := by
    apply tensor_left_ext
    intro x y z
    change assoc K A Y Z X (crossing Q X (Y ⊗ Z) (assoc K A X Y Z (tmul K A (tmul K A x y) z))) = _
    rw [assoc_tmul]
    exact hexagon_forward_tmul X Y Z Q x y z
  hexagon_reverse X Y Z := by
    apply tensor_right_ext
    intro x y z
    change (assoc K A Z X Y).symm (crossing Q (X ⊗ Y) Z
      ((assoc K A X Y Z).symm (tmul K A x (tmul K A y z)))) = _
    rw [assoc_symm_tmul]
    exact hexagon_reverse_tmul X Y Z Q x y z

end

end Turaev94.FiniteProjectiveRep
