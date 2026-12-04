/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.SeparatedSignature
public import Turaev94.ModularCategories.Basic
import Turaev94.ModularCategories.ModularProofs.Balancing

/-!
# Normalization under a separated Kirby circle

For the positive circle the extra factor in the color sum is the positive
Gauss sum. Multiplication by the anomaly converts it to the square of the
rank. For the negative circle the extra factor is the anomaly itself.
The exponents use the signature of the real surgery form in II.(2.2.a).
-/

@[expose] public section

namespace Turaev94.ModularCategory

open CategoryTheory MonoidalCategory KirbyCalculus TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [Fintype I] [DecidableEq I] (F : ModularCategory K C I) (rank : F.RankChoice)

private theorem positive_gauss_sum_eq (D Δ : Kˣ) (hD : D.val = rank.D)
    (hΔ : Δ.val = F.anomaly) : F.framedUnknotSum 1 = ((D ^ 2 * Δ⁻¹ : Kˣ) : K) := by
  apply Δ.isUnit.mul_left_inj.mp
  calc
    F.framedUnknotSum 1 * Δ.val = F.globalDimension := hΔ ▸ F.framedUnknotSum_mul_anomaly
    _ = D.val ^ 2 := (hD ▸ rank.sq).symm
    _ = _ := by rw [← Units.val_mul, inv_mul_cancel_right, Units.val_pow_eq_pow_val]

/-- The scalar contributed by a positive or negative separated circle cancels
the shift in both normalization exponents. -/
theorem normalization_mul_framedUnknotSum (s : KirbySign) (σ : ℤ) (m : ℕ)
    (D Δ : Kˣ) (hD : D.val = rank.D) (hΔ : Δ.val = F.anomaly) :
    ((Δ ^ (σ + s.framing) * D ^ (-(σ + s.framing) - ((m + 1 : ℕ) : ℤ) - 1) : Kˣ) : K) *
        F.framedUnknotSum s.framing =
      ((Δ ^ σ * D ^ (-σ - (m : ℤ) - 1) : Kˣ) : K) := by
  let k := -σ - (m : ℤ) - 1
  cases s with
  | positive =>
    change ((Δ ^ (σ + 1) * D ^ (-(σ + 1) - ((m + 1 : ℕ) : ℤ) - 1) : Kˣ) : K) *
      F.framedUnknotSum 1 = ((Δ ^ σ * D ^ k : Kˣ) : K)
    rw [F.positive_gauss_sum_eq rank D Δ hD hΔ, ← Units.val_mul]
    apply congrArg Units.val
    have he : -(σ + 1) - ((m + 1 : ℕ) : ℤ) - 1 = k - 2 := by dsimp [k]; omega
    rw [he, zpow_add, zpow_one, zpow_sub, zpow_ofNat]
    generalize Δ ^ σ = a
    generalize D ^ k = b
    generalize D ^ 2 = d
    change a * Δ * (b * d⁻¹) * (d * Δ⁻¹) = a * b
    calc
      _ = (a * b) * (Δ * Δ⁻¹) * (d⁻¹ * d) := by ac_rfl
      _ = _ := by simp
  | negative =>
    change ((Δ ^ (σ + -1) * D ^ (-(σ + -1) - ((m + 1 : ℕ) : ℤ) - 1) : Kˣ) : K) *
      F.anomaly = ((Δ ^ σ * D ^ k : Kˣ) : K)
    rw [← hΔ, ← Units.val_mul]
    apply congrArg Units.val
    have he : -(σ + -1) - ((m + 1 : ℕ) : ℤ) - 1 = k := by dsimp [k]; omega
    rw [he, zpow_add, zpow_neg_one]
    generalize Δ ^ σ = a
    generalize D ^ k = b
    calc
      _ = (a * b) * (Δ⁻¹ * Δ) := by ac_rfl
      _ = _ := by simp

/-- The normalization of the actual stabilized linking matrix absorbs its signed
Gauss sum, for any original surgery pair. -/
theorem normalization_insertKirbyCircle {m : ℕ} (P : SurgeryPair C m) (disk : P.SeparatedDisk)
    (s : KirbySign) (D Δ : Kˣ) (hD : D.val = rank.D) (hΔ : Δ.val = F.anomaly) :
    let Q := P.insertKirbyCircle disk s
    ((Δ ^ Q.link.signature * D ^ (-Q.link.signature - ((m+1 : ℕ) : ℤ) - 1) : Kˣ) : K) *
        F.framedUnknotSum s.framing =
      ((Δ ^ P.link.signature * D ^ (-P.link.signature - (m : ℤ) - 1) : Kˣ) : K) := by
  dsimp only [SurgeryPair.insertKirbyCircle]
  rw [FramedLinkDiagram.signature_insertKirbyCircle]
  exact F.normalization_mul_framedUnknotSum rank s P.link.signature m D Δ hD hΔ

end Turaev94.ModularCategory
