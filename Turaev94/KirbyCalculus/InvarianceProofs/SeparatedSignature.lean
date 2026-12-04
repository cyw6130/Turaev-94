/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.Moves

/-!
# The signature of a separated Kirby stabilization

Inserting the round circle into an empty disk introduces no crossings. The first
row and column of the surgery form therefore split off the one-dimensional form
given by the sign of the new component. The characteristic polynomial records
the change of the spectrum with multiplicity, also for a singular old form.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.FramedLinkDiagram

open Set Polynomial

variable {m : ℕ} (D : FramedLinkDiagram m) (s : KirbySign) (c : ℂ) (r : ℝ)
  (hr : 0 < r) (h : ∀ a : LinkParameter m, r < dist (D.projected a) c)

private def crossingEmbedding (m : ℕ) :
    LinkParameter m × LinkParameter m ↪ LinkParameter (m + 1) × LinkParameter (m + 1) :=
  let inc : LinkParameter m ↪ LinkParameter (m + 1) :=
    ⟨includedParameter, fun _ _ he ↦ Prod.ext (Fin.succ_injective _ (congrArg Prod.fst he))
      (congrArg (fun p : LinkParameter (m + 1) ↦ p.2) he)⟩
  inc.prodMap inc

private theorem crossings_insertKirbyCircle :
    (D.insertKirbyCircle s c r hr h).finite_crossings.toFinset =
      D.finite_crossings.toFinset.map (crossingEmbedding m) := by
  classical
  let E := D.insertKirbyCircle s c r hr h
  have apart (t : Ico (0 : ℝ) (2 * Real.pi)) (b : LinkParameter m) :
      E.projected (0,t) ≠ E.projected (includedParameter b) := by
    intro he
    have hz := Metric.mem_sphere.mp (circleMap_mem_sphere c hr.le t.val)
    change circleMap c r t.val = D.projected b at he
    rw [he] at hz
    exact (h b).ne' hz
  ext ⟨a,b⟩
  simp only [Set.Finite.mem_toFinset, Finset.mem_map]
  constructor
  · intro hp
    obtain ⟨t,rfl⟩ | ⟨x,rfl⟩ := new_or_old a
    · obtain ⟨u,rfl⟩ | ⟨y,rfl⟩ := new_or_old b
      · exact (lt_irrefl (0 : ℝ) hp.2).elim
      · exact (apart t y hp.1).elim
    · obtain ⟨t,rfl⟩ | ⟨y,rfl⟩ := new_or_old b
      · exact (apart t x hp.1.symm).elim
      · exact ⟨(x,y), hp, rfl⟩
  · rintro ⟨⟨x,y⟩, hp, he⟩
    rw [← he]
    exact hp

private theorem overcrossingSum_insert (i j : Fin (m + 1)) :
    (D.insertKirbyCircle s c r hr h).overcrossingSum i j =
      ∑ p ∈ D.finite_crossings.toFinset, if p.1.1.succ = i ∧ p.2.1.succ = j then
        (if 0 < D.tangentDet p.1 p.2 then 1 else -1) else 0 := by
  unfold overcrossingSum
  rw [crossings_insertKirbyCircle, Finset.sum_map]
  rfl

/-- The round core inserted in the displayed disk has no self-crossings. -/
@[simp]
theorem writhe_insertKirbyCircle_zero :
    (D.insertKirbyCircle s c r hr h).writhe 0 = 0 := by
  simp only [writhe, overcrossingSum_insert, Fin.succ_ne_zero, false_and, ite_false,
    Finset.sum_const_zero]

/-- The row of the separated component has no mixed entries. -/
@[simp]
theorem linkingMatrix_insertKirbyCircle_zero_succ (i : Fin m) :
    (D.insertKirbyCircle s c r hr h).linkingMatrix 0 i.succ = 0 := by
  simp [linkingMatrix, overcrossingSum_insert, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero i)]

/-- Inserting a separated component preserves every entry of the old surgery form. -/
@[simp]
theorem linkingMatrix_insertKirbyCircle_succ_succ (i j : Fin m) :
    (D.insertKirbyCircle s c r hr h).linkingMatrix i.succ j.succ = D.linkingMatrix i j := by
  by_cases hij : i = j
  · subst j
    simp
  · simp only [linkingMatrix, Fin.succ_inj, hij, ↓reduceIte, overcrossingSum_insert]
    rfl

private theorem charpoly_insertKirbyCircle :
    ((D.insertKirbyCircle s c r hr h).linkingMatrix.map ((↑) : ℤ → ℝ)).charpoly =
      (X - C (s.framing : ℝ)) * (D.linkingMatrix.map ((↑) : ℤ → ℝ)).charpoly := by
  let A := (D.insertKirbyCircle s c r hr h).linkingMatrix.map ((↑) : ℤ → ℝ)
  let B := D.linkingMatrix.map ((↑) : ℤ → ℝ)
  have minor : A.charmatrix.submatrix Fin.succ Fin.succ = B.charmatrix := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [Matrix.charmatrix_apply_eq, A, B, Matrix.map_apply]
    · simp [Matrix.charmatrix_apply_ne, he, A, B, Matrix.map_apply]
  change A.charmatrix.det = _ * B.charmatrix.det
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have off (j : Fin m) : A.charmatrix 0 j.succ = 0 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (Ne.symm (Fin.succ_ne_zero j))]
    simp [A, Matrix.map_apply]
  simp only [off, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero, minor, Matrix.charmatrix_apply_eq]
  simp [A, B, Matrix.map_apply]

private noncomputable def eigenvalueSign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

private theorem signature_eq_sum_roots {n : ℕ} (L : FramedLinkDiagram n) :
    L.signature = (((L.linkingMatrix.map ((↑) : ℤ → ℝ)).charpoly.roots).map eigenvalueSign).sum := by
  rw [L.linkingMatrix_isHermitian.roots_charpoly_eq_eigenvalues, Multiset.map_map,
    Finset.sum_map_val]
  rfl

/-- Both special Kirby moves shift the signature by the absolute framing of the new circle. -/
theorem signature_insertKirbyCircle :
    (D.insertKirbyCircle s c r hr h).signature = D.signature + s.framing := by
  rw [signature_eq_sum_roots, charpoly_insertKirbyCircle, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_singleton, ← signature_eq_sum_roots, add_comm]
  cases s <;> norm_num [eigenvalueSign, KirbySign.framing]

end Turaev94.KirbyCalculus.FramedLinkDiagram
