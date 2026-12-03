/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.RepProofs.Tensor
public import Turaev94.RibbonHopf.DrinfeldProofs.Expansion

/-!
# The positive crossing on representations
-/

@[expose] public section

namespace Turaev94.FiniteProjectiveRep

open CategoryTheory MonoidalCategory TauCeti BialgebraModule
open scoped TensorProduct

noncomputable section

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

variable (Q : QuasitriangularHopfAlgebra K A) (X Y : FiniteProjectiveRep K A)

theorem comm_pair_action (t : A ⊗[K] A) (z : X ⊗[K] Y) :
    TensorProduct.comm K X Y (tensorPairAction K A X Y t z) =
      tensorPairAction K A Y X (TensorLeg.flip K A t) (TensorProduct.comm K X Y z) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu =>
    simp only [TensorLeg.flip, map_add, LinearMap.add_apply] at *
    rw [ht, hu]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x y => simp [TensorLeg.flip]

/-- The ground-linear crossing before lifting it to an intertwiner. -/
def crossingBase : Tensor K A X Y ≃ₗ[K] Tensor K A Y X :=
  (tensorEquiv K A X Y).trans <|
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _ (Units.map
      (tensorPairAction K A X Y).toMonoidHom Q.rMatrix)).trans <|
    (TensorProduct.comm K X Y).trans (tensorEquiv K A Y X).symm

private theorem crossingBase_apply (z : Tensor K A X Y) :
    tensorEquiv K A Y X (crossingBase Q X Y z) =
      TensorProduct.comm K X Y (tensorPairAction K A X Y Q.rMatrix.val (tensorEquiv K A X Y z)) := by
  simp [crossingBase]

/-- Flip after the universal R-matrix, as an equivariant equivalence. -/
def crossing : Tensor K A X Y ≃ₗ[A] Tensor K A Y X where
  __ := crossingBase Q X Y
  map_smul' a z := by
    apply (tensorEquiv K A Y X).injective
    change tensorEquiv K A Y X (crossingBase Q X Y (a • z)) =
      tensorEquiv K A Y X (a • crossingBase Q X Y z)
    rw [tensorEquiv_smul, crossingBase_apply, crossingBase_apply, tensorEquiv_smul,
      tensorAction_apply, tensorAction_apply]
    rw [← mul_apply_eq_comp, ← map_mul, Q.intertwine, map_mul, mul_apply_eq_comp,
      comm_pair_action]
    simp [TensorLeg.flip]

theorem tensorEquiv_crossing (z : Tensor K A X Y) :
    tensorEquiv K A Y X (crossing Q X Y z) =
      TensorProduct.comm K X Y (tensorPairAction K A X Y Q.rMatrix.val (tensorEquiv K A X Y z)) :=
  crossingBase_apply Q X Y z

theorem crossing_tmul_sum {s : Finset (A × A)} (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2)
    (x : X) (y : Y) :
    crossing Q X Y (tmul K A x y) = ∑ i ∈ s, tmul K A (i.2 • y) (i.1 • x) := by
  apply (tensorEquiv K A Y X).injective
  simp [tensorEquiv_crossing, hs]

/-- The categorical crossing on two finite projective representations. -/
def crossingIso : X ⊗ Y ≅ Y ⊗ X := repIso (crossing Q X Y)

theorem crossingIso_tmul {s : Finset (A × A)} (hs : Q.rMatrix.val = ∑ i ∈ s, i.1 ⊗ₜ[K] i.2)
    (x : X) (y : Y) :
    (crossingIso Q X Y).hom.hom.hom (tmul K A x y) =
      ∑ i ∈ s, tmul K A (i.2 • y) (i.1 • x) := crossing_tmul_sum Q X Y hs x y

end

end Turaev94.FiniteProjectiveRep
