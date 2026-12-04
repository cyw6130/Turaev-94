/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.TwistMultiplicity
public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideLinking
public import Mathlib.Data.Matrix.Block

/-!
# Integral changes of basis for the geometric Kirby moves

Clearing each meridian entry splits off the unit form over the integers.
For a slide, adding the stationary row and its corresponding column gives
the form on the new components.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory Matrix

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m}

/-- In the meridian-first ordering the upper triangular change of basis has
the meridian linking numbers in its first row. Its inverse clears those
entries over the integers and splits off the rank-one positive form. -/
theorem FennRourkeInsertion.linkingMatrix_congruence {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q) :
    let label := Sum.elim (fun _ : Fin 1 ↦ h.components 0) (fun i : Fin m ↦ h.components i.succ)
    let row : Matrix (Fin 1) (Fin m) ℤ := Matrix.of fun _ j ↦ Q.link.linkingMatrix (h.components 0) (h.components j.succ)
    let S := fromBlocks 1 row 0 1
    IsUnit S ∧ Q.link.linkingMatrix.submatrix label label =
      S.transpose * fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 P.link.linkingMatrix * S := by
  let row : Matrix (Fin 1) (Fin m) ℤ := Matrix.of fun _ j ↦ Q.link.linkingMatrix (h.components 0) (h.components j.succ)
  let label := Sum.elim (fun _ : Fin 1 ↦ h.components 0) (fun i : Fin m ↦ h.components i.succ)
  change IsUnit (fromBlocks 1 row 0 1) ∧ Q.link.linkingMatrix.submatrix label label =
    (fromBlocks 1 row 0 1).transpose * fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 P.link.linkingMatrix * fromBlocks 1 row 0 1
  constructor
  · apply isUnit_iff_exists.mpr
    refine ⟨fromBlocks 1 (-row) 0 1,?_,?_⟩ <;> rw [fromBlocks_multiply] <;> simp
  · rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
    simp
    ext a b
    rcases a with a | i <;> rcases b with b | j
    · have e : a = b := Subsingleton.elim _ _
      simp [e,h.meridian_framing,label]
    · rfl
    · exact Q.link.linkingMatrix_symm _ _
    · change Q.link.linkingMatrix (h.components i.succ) (h.components j.succ) =
        (row.transpose * row) i j + P.link.linkingMatrix i j
      have prod : (row.transpose * row) i j = row 0 i * row 0 j := by
        change (∑ k : Fin 1, row k i * row k j) = _
        exact Fin.sum_univ_one _
      rw [prod,add_comm (row 0 i * row 0 j)]
      by_cases eq : i = j
      · subst j
        simpa only [FramedLinkDiagram.linkingMatrix_diag,pow_two,row,Matrix.of_apply] using h.framings i
      · exact h.linkingMatrix_succ_succ_of_ne eq

/-- The integral surgery form of either oriented slide is the transvection
determined by the moving and stationary components. -/
theorem HandleSlide.linkingMatrix_eq_transvection {Q : SurgeryPair C m} (h : HandleSlide P Q) :
    let E := transvection h.moving h.stationary (if h.sameDirection then (1 : ℤ) else -1)
    Q.link.linkingMatrix.submatrix h.components h.components = E * P.link.linkingMatrix * E.transpose :=
  h.linkingMatrix_eq_transvection_of_mixed h.linkingMatrix_moving_of_ne

end Turaev94.KirbyCalculus
