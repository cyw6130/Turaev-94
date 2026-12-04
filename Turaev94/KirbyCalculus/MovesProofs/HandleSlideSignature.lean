/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideForm
import Turaev94.KirbyCalculus.MovesProofs.Signature

/-!
# Congruence for a band-sum surgery matrix

The only mixed linking numbers needed are those pairing the moving component
with a different component. The other entries and the diagonal follow from
the handle-slide record. An elementary integral row and column operation
then gives the same signature, including for singular surgery forms.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.HandleSlide

open CategoryTheory Matrix

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m} (h : HandleSlide P Q)

/-- Mixed linking-number additivity along the pants gives a unimodular
congruence on the whole integral surgery form. -/
theorem linkingMatrix_eq_transvection_of_mixed
    (mixed : ∀ k, k ≠ h.moving →
      Q.link.linkingMatrix (h.components h.moving) (h.components k) =
        P.link.linkingMatrix h.moving k +
          (if h.sameDirection then 1 else -1) * P.link.linkingMatrix h.stationary k) :
    let E := transvection h.moving h.stationary (if h.sameDirection then (1 : ℤ) else -1)
    Q.link.linkingMatrix.submatrix h.components h.components = E * P.link.linkingMatrix * E.transpose := by
  dsimp only
  have tr (ε : ℤ) : (transvection h.moving h.stationary ε).transpose =
      transvection h.stationary h.moving ε := by simp [transvection]
  ext i j
  change Q.link.linkingMatrix (h.components i) (h.components j) = _
  by_cases hi : i = h.moving
  · subst i
    by_cases hj : j = h.moving
    · subst j
      exact h.linkingMatrix_moving_moving
    · rw [tr,mul_transvection_apply_of_ne _ _ _ _ hj,transvection_mul_apply_same,mixed _ hj]
  · by_cases hj : j = h.moving
    · subst j
      rw [tr,mul_transvection_apply_same,transvection_mul_apply_of_ne _ _ _ _ hi,
        transvection_mul_apply_of_ne _ _ _ _ hi,Q.link.linkingMatrix_symm,mixed _ hi,
        P.link.linkingMatrix_symm h.moving i,P.link.linkingMatrix_symm h.stationary i]
    · rw [tr,mul_transvection_apply_of_ne _ _ _ _ hj,transvection_mul_apply_of_ne _ _ _ _ hi,
        h.linkingMatrix_eq_of_ne_moving hi hj]

/-- Under the mixed linking-number formula the surgery signature survives
an arbitrarily relabeled handle slide in either orientation. -/
theorem signature_eq_of_mixed
    (mixed : ∀ k, k ≠ h.moving →
      Q.link.linkingMatrix (h.components h.moving) (h.components k) =
        P.link.linkingMatrix h.moving k +
          (if h.sameDirection then 1 else -1) * P.link.linkingMatrix h.stationary k) :
    P.link.signature = Q.link.signature := by
  let ε : ℤ := if h.sameDirection then 1 else -1
  let E := transvection h.moving h.stationary ε
  let U := transvection h.stationary h.moving (ε : ℝ)
  have unit : IsUnit U := (isUnit_iff_isUnit_det _).mpr (by simp [U,h.different.symm])
  apply P.link.signature_eq_of_reindexed_congruence Q.link h.components U unit
  have eq : Q.link.linkingMatrix.submatrix h.components h.components = E * P.link.linkingMatrix * E.transpose :=
    h.linkingMatrix_eq_transvection_of_mixed mixed
  have cast := congrArg (fun A : Matrix (Fin m) (Fin m) ℤ ↦ (Int.castRingHom ℝ).mapMatrix A) eq
  have left : (Int.castRingHom ℝ).mapMatrix E = U.transpose := by
    ext i j
    simp [E,U,transvection,Matrix.one_apply,Matrix.single_apply,and_comm,eq_comm]
  change E.map (Int.castRingHom ℝ) = U.transpose at left
  simp only [RingHom.mapMatrix_apply,Matrix.map_mul,Matrix.transpose_map,left,transpose_transpose] at cast
  exact cast

end Turaev94.KirbyCalculus.HandleSlide
