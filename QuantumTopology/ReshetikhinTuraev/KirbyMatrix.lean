/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import QuantumTopology.ReshetikhinTuraev.SurgerySum

/-!
# Changes of the integral linking matrix under Kirby moves
Index zero denotes the new split component. Sliding the moving component onto
the stationary component adds the signed stationary basis vector to the moving one.
-/

@[expose] public section

namespace QuantumTopology

variable {m : ℕ}

/-- Orthogonal sum of the signed one-by-one block and the old linking matrix. -/
def blowUpMatrix (B : Matrix (Fin m) (Fin m) ℤ) (ε : ℤˣ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons ε.val 0) fun i ↦ Fin.cons 0 (B i))

/-- Integral basis change induced by an oriented slide between distinct components. -/
def slideMatrix (B : Matrix (Fin m) (Fin m) ℤ) (moving stationary : Fin m)
    (_hne : moving ≠ stationary) (ε : ℤˣ) :
    Matrix (Fin m) (Fin m) ℤ :=
  let P := Matrix.transvection stationary moving ε.val
  P.transpose * B * P

end QuantumTopology
