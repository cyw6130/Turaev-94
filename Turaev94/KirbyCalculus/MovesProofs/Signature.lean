/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.LinkDiagram
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Inertia of the real surgery form

The eigenvalue convention for the surgery signature agrees with the difference of
the positive and negative indices of the associated real quadratic form. This
identification also covers degenerate linking matrices.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.FramedLinkDiagram

open Matrix QuadraticForm QuadraticMap

private theorem equivalent_congruence {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (hU : IsUnit U) :
    (U.transpose * A * U).toQuadraticForm'.Equivalent A.toQuadraticForm' := by
  refine ⟨{ toLinearEquiv := U.toLinearEquiv' hU.invertible, map_app' := ?_ }⟩
  intro x
  change Matrix.toLinearMap₂' ℝ A (U *ᵥ x) (U *ᵥ x) = Matrix.toLinearMap₂' ℝ (U.transpose * A * U) x x
  simp only [Matrix.toLinearMap₂'_apply', ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm (A *ᵥ (U *ᵥ x))]

private theorem equivalent_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) :
    A.toQuadraticForm'.Equivalent (weightedSumSquares ℝ h.eigenvalues) := by
  let U : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
  have diag : U.transpose * A * U = diagonal h.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp, U] using h.conjStarAlgAut_star_eigenvectorUnitary
  have eq := (equivalent_congruence A U (Unitary.isUnit_coe (U := h.eigenvectorUnitary))).symm
  rw [diag] at eq
  convert eq using 1
  ext x
  simp only [weightedSumSquares_apply, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', Matrix.mulVec_diagonal, dotProduct, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Turaev's signature counts positive dimensions minus negative dimensions. -/
theorem signature_eq_sigPos_sub_sigNeg {n : ℕ} (L : FramedLinkDiagram n) :
    let q := (L.linkingMatrix.map ((↑) : ℤ → ℝ)).toQuadraticForm'
    L.signature = (sigPos q : ℤ) - sigNeg q := by
  dsimp only
  let w := L.linkingMatrix_isHermitian.eigenvalues
  have h := equivalent_eigenvalues L.linkingMatrix_isHermitian
  rw [sigPos_of_equiv_weightedSumSquares h, sigNeg_of_equiv_weightedSumSquares h]
  change (∑ i, if 0 < w i then (1 : ℤ) else if w i < 0 then -1 else 0) = _
  have count (p : Fin n → Prop) [DecidablePred p] :
      ({i | p i}.ncard : ℤ) = ∑ i, if p i then 1 else 0 := by
    rw [Finset.sum_boole]
    norm_cast
    rw [← Set.ncard_coe_finset]
    congr
    ext i
    simp
  rw [count, count, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (if 0 < w i then (1 : ℤ) else if w i < 0 then -1 else 0) =
    (if 0 < w i then 1 else 0) - (if w i < 0 then 1 else 0)
  rcases lt_trichotomy (w i) 0 with hn | hz | hp
  · simp [hn, hn.asymm]
  · simp [hz]
  · simp [hp, hp.asymm]

/-- Congruence by an invertible real matrix preserves the surgery signature. -/
theorem signature_eq_of_congruent {n : ℕ} (L M : FramedLinkDiagram n)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : IsUnit U)
    (congruent : M.linkingMatrix.map ((↑) : ℤ → ℝ) =
      U.transpose * L.linkingMatrix.map ((↑) : ℤ → ℝ) * U) :
    L.signature = M.signature := by
  have eq := equivalent_congruence (L.linkingMatrix.map ((↑) : ℤ → ℝ)) U hU
  rw [← congruent] at eq
  rw [signature_eq_sigPos_sub_sigNeg, signature_eq_sigPos_sub_sigNeg, eq.sigPos_eq, eq.sigNeg_eq]

/-- A real change of basis followed by renumbering also preserves the
signature. The two diagrams may use different labels for every component. -/
theorem signature_eq_of_reindexed_congruence {n : ℕ} (L M : FramedLinkDiagram n)
    (labels : Fin n ≃ Fin n) (U : Matrix (Fin n) (Fin n) ℝ) (hU : IsUnit U)
    (congruent : (M.linkingMatrix.map ((↑) : ℤ → ℝ)).submatrix labels labels =
      U.transpose * L.linkingMatrix.map ((↑) : ℤ → ℝ) * U) :
    L.signature = M.signature := by
  let V := Equiv.Perm.permMatrix ℝ labels.symm
  have hv : IsUnit V := by
    change IsUnit ((permMatrixHom (R := ℝ) (n := Fin n)) labels)
    exact (Group.isUnit labels).map _
  have reindex : V.transpose * M.linkingMatrix.map ((↑) : ℤ → ℝ) * V =
      (M.linkingMatrix.map ((↑) : ℤ → ℝ)).submatrix labels labels := by
    simp only [V,transpose_permMatrix,Equiv.Perm.inv_def,Equiv.symm_symm,
      Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
    rfl
  have a := equivalent_congruence (L.linkingMatrix.map ((↑) : ℤ → ℝ)) U hU
  have b := equivalent_congruence (M.linkingMatrix.map ((↑) : ℤ → ℝ)) V hv
  rw [reindex,congruent] at b
  have e := a.symm.trans b
  rw [signature_eq_sigPos_sub_sigNeg,signature_eq_sigPos_sub_sigNeg,e.sigPos_eq,e.sigNeg_eq]

end Turaev94.KirbyCalculus.FramedLinkDiagram
