/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Turaev94.ModularCategories.ModularProofs.ModularMatrices
import Turaev94.ModularCategories.ModularProofs.Presentation

/-!
# The projective modular-group action of Turaev II.3.8–3.9
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti
open scoped MatrixGroups

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

namespace Providers.ModularGroup

/-- The normalized Hopf and inverse twist matrices give the projective action of II.3.9. -/
theorem result [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (rank : F.RankChoice) :
    ∃ (D Δ : Kˣ) (s t : Matrix.GeneralLinearGroup I K),
      D.val = rank.D ∧ Δ.val = F.anomaly ∧
      F.hopfLinkMatrix ^ 2 = (D.val ^ 2) • F.dualityMatrix ∧
      (Δ.val * D.inv ^ 2) • (F.hopfLinkMatrix * F.twistMatrix 1 * F.hopfLinkMatrix) =
        F.twistMatrix (-1) * F.hopfLinkMatrix * F.dualityMatrix * F.twistMatrix (-1) ∧
      s.val = D.inv • F.hopfLinkMatrix ∧ t.val = F.twistMatrix (-1) ∧
      s ^ 4 = 1 ∧ (t.val * s.val) ^ 3 = (Δ.val * D.inv) • s.val ^ 2 ∧
      ∃! ρ : SL(2, ℤ) →* Matrix.ProjGenLinGroup I K,
        ρ ModularGroup.S = Matrix.ProjGenLinGroup.mk s ∧
        ρ ModularGroup.T = Matrix.ProjGenLinGroup.mk t := by
  obtain ⟨D, hD⟩ := F.isUnit_rank rank
  obtain ⟨Δ, hΔ⟩ := F.isUnit_anomaly
  have hG : D.val ^ 2 = F.globalDimension := hD ▸ rank.sq
  let S := F.hopfLinkMatrix
  let J := F.dualityMatrix
  let P := F.twistMatrix 1
  let B := F.twistMatrix (-1)
  let A := D.inv • S
  have hS : S ^ 2 = D.val ^ 2 • J := hG.symm ▸ F.hopfLinkMatrix_sq
  have hJ : J ^ 2 = 1 := F.dualityMatrix_sq
  have hBP : B * P = 1 := by simpa only [neg_neg] using F.twistMatrix_mul_neg (-1)
  have hPB : P * B = 1 := F.twistMatrix_mul_neg 1
  have hcancel : D.inv ^ 2 * D.val ^ 2 = 1 := by rw [← mul_pow, D.inv_val, one_pow]
  have hST : (Δ.val * D.inv ^ 2) • (S * P * S) = B * S * J * B := by
    have hc : Δ.val * D.inv ^ 2 * F.framedUnknotSum 1 = 1 := by
      rw [mul_right_comm, hΔ, mul_comm F.anomaly, F.framedUnknotSum_mul_anomaly, ← hG, mul_comm]
      exact hcancel
    change _ • (F.hopfLinkMatrix * F.twistMatrix 1 * F.hopfLinkMatrix) = _
    rw [F.hopfLinkMatrix_twist_mul, smul_smul, hc, one_smul]
    change B * J * S * B = B * S * J * B
    rw [Matrix.mul_assoc B J, F.dualityMatrix_commute_hopfLinkMatrix.eq, ← Matrix.mul_assoc]
  have hA : A ^ 2 = J := by
    change (D.inv • S) ^ 2 = J
    rw [smul_pow, hS, smul_smul, hcancel, one_smul]
  have hA4 : A ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hA, hJ]
  let s : Matrix.GeneralLinearGroup I K :=
    ⟨A, A ^ 3, by simpa only [← pow_succ'] using hA4, by simpa only [← pow_succ] using hA4⟩
  let t : Matrix.GeneralLinearGroup I K := ⟨B, P, hBP, hPB⟩
  have hs : s ^ 4 = 1 := Units.ext hA4
  let u := Δ * D⁻¹
  have hnorm : B * A * J * B = u.val • (A * P * A) := by
    change B * (D.inv • S) * J * B = (Δ.val * D.inv) • ((D.inv • S) * P * (D.inv • S))
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← hST, smul_smul]
    congr 1
    ring
  have jbj : J * (B * J) = B := by
    rw [← Matrix.mul_assoc, (F.dualityMatrix_commute_twistMatrix (-1)).eq, Matrix.mul_assoc,
      ← sq, hJ, mul_one]
  have aja : A * (J * A) = 1 := by
    rw [← hA]
    simpa only [sq, pow_succ, pow_zero, one_mul, mul_assoc] using hA4
  have ht : (B * A) ^ 3 = u.val • A ^ 2 := by
    calc
      _ = (B * A * J * B) * (J * A * B * A) := by
        have e := congrArg (fun m : Matrix I I K ↦ B * A * m * A * B * A) jbj
        simpa only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc] using e.symm
      _ = _ := by
        rw [hnorm, Matrix.smul_mul]
        congr 1
        have e := congrArg (fun m : Matrix I I K ↦ A * P * m * B * A) aja
        simpa only [Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc P B, hPB,
          one_mul, sq] using e
  refine ⟨D, Δ, s, t, hD, hΔ, hS, hST, rfl, rfl, hs, ht, ?_⟩
  apply ModularPresentation.existsUnique_hom
  · rw [← map_pow, hs, map_one]
  · have eu : (Matrix.GeneralLinearGroup.scalar I u).val = u.val • (1 : Matrix I I K) := by
      ext i j
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply, Matrix.diagonal_apply, mul_ite]
    have eg : (t * s) ^ 3 = Matrix.GeneralLinearGroup.scalar I u * s ^ 2 := by
      apply Units.ext
      change (B * A) ^ 3 = (Matrix.GeneralLinearGroup.scalar I u).val * A ^ 2
      rw [eu, Matrix.smul_mul, one_mul, ht]
    rw [← map_mul, ← map_pow, eg, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul, map_pow]

end Providers.ModularGroup

end Turaev94
