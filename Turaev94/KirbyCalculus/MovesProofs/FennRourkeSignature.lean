/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.FennRourke
import Turaev94.KirbyCalculus.MovesProofs.Signature
import Turaev94.KirbyCalculus.InvarianceProofs.SeparatedSignature

/-!
# The surgery form of a Fenn–Rourke insertion

Clearing the meridian row and column subtracts the outer product of its
mixed linking numbers. Its diagonal correction is precisely the prescribed
change of framing. For a link with at most one original component this
determines the entire signature shift.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.FennRourkeInsertion

open CategoryTheory Matrix

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q)

/-- Blow-down changes the signature by one if the mixed entries of the
old components obey the meridian linking-number formula. -/
theorem signature_eq_add_one_of_mixed
    (mixed : ∀ i j : Fin m, i ≠ j →
      Q.link.linkingMatrix (h.components i.succ) (h.components j.succ) =
        P.link.linkingMatrix i j + Q.link.linkingMatrix (h.components 0) (h.components i.succ) *
          Q.link.linkingMatrix (h.components 0) (h.components j.succ)) :
    Q.link.signature = P.link.signature + 1 := by
  classical
  let disk := P.nonempty_separatedDisk.some
  let L := P.link.insertKirbyCircle .positive disk.center disk.radius disk.positive disk.outside_link
  let B := L.linkingMatrix.map ((↑) : ℤ → ℝ)
  let v : Fin (m+1) → ℝ := Fin.cons 0 (fun i ↦ (Q.link.linkingMatrix (h.components 0) (h.components i.succ) : ℝ))
  let N : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := fun i j ↦ if i = 0 then v j else 0
  have Nrow (i j) : N i j = if i = 0 then v j else 0 := rfl
  have v0 : v 0 = 0 := rfl
  have vs (i : Fin m) : v i.succ = (Q.link.linkingMatrix (h.components 0) (h.components i.succ) : ℝ) := rfl
  have sq : N * N = 0 := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [Nrow,v0]
  have unit : IsUnit (1 + N) := isUnit_iff_exists.mpr ⟨1-N,by
    simp [mul_sub,add_mul,sq],by simp [sub_mul,mul_add,sq]⟩
  have b00 : B 0 0 = 1 := by simp [B,L,KirbySign.framing]
  have b0 (i : Fin m) : B 0 i.succ = 0 := by simp [B,L]
  have bs (i : Fin m) : B i.succ 0 = 0 := by
    change (L.linkingMatrix i.succ 0 : ℝ) = 0
    rw [L.linkingMatrix_symm]
    exact b0 i
  have bss (i j : Fin m) : B i.succ j.succ = (P.link.linkingMatrix i j : ℝ) := by
    simp [B,L]
  have bn (i j) : (B*N) i j = B i 0 * v j := by
    simp [Matrix.mul_apply,Nrow]
  have nb (i j) : (N.transpose*B) i j = v i * B 0 j := by
    simp [Matrix.mul_apply,Matrix.transpose_apply,Nrow]
  have nbn (i j) : (N.transpose*(B*N)) i j = v i * v j := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [Matrix.transpose_apply,Nrow,bn,b00]
  have congruence : (Q.link.linkingMatrix.map ((↑) : ℤ → ℝ)).submatrix h.components h.components =
      (1+N).transpose * B * (1+N) := by
    rw [transpose_add,transpose_one,add_mul,one_mul,mul_add,mul_one,add_mul,mul_assoc]
    ext i j
    simp only [Matrix.add_apply,bn,nb,nbn,Matrix.submatrix_apply,Matrix.map_apply]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp [v0,b00,h.meridian_framing]
      | succ j =>
        simp [v0,vs,b00,b0]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp [v0,vs,b00,bs,
          Q.link.linkingMatrix_symm (h.components i.succ) (h.components 0)]
      | succ j =>
        have hij : Q.link.linkingMatrix (h.components i.succ) (h.components j.succ) =
            P.link.linkingMatrix i j + Q.link.linkingMatrix (h.components 0) (h.components i.succ) *
              Q.link.linkingMatrix (h.components 0) (h.components j.succ) := by
          by_cases e : i = j
          · subst j
            simpa only [FramedLinkDiagram.linkingMatrix_diag,pow_two] using h.framings i
          · exact mixed i j e
        simp [vs,bs,b0,bss,hij]
  exact (L.signature_eq_of_reindexed_congruence Q.link h.components _ unit congruence).symm.trans
    (P.link.signature_insertKirbyCircle .positive disk.center disk.radius disk.positive disk.outside_link)

include h in
/-- The generalized insertion on a knot or an empty surgery link always
increases the surgery signature by one, for any number of enclosed strands. -/
theorem signature_eq_add_one_of_le_one (hm : m ≤ 1) :
    Q.link.signature = P.link.signature + 1 := by
  apply h.signature_eq_add_one_of_mixed
  intro i j ne
  exact (ne (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim

end Turaev94.KirbyCalculus.FennRourkeInsertion
