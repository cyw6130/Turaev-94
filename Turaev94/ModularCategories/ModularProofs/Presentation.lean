/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.GroupTheory.OrderOfElement

/-!
# The modular group on its standard generators

Writing `x = S` and `y = TS` gives the central relation `x² = y³`.
Between an initial power of `x` and a terminal power of `y`, reduced
words consist of blocks `yx` and `y²x`. Up to sign these act by the two
positive elementary shears. A nonempty sequence strictly increases the
sum of the coordinates of a positive vector.
-/

@[expose] public section

namespace Turaev94.ModularPresentation

open Matrix ModularGroup
open scoped MatrixGroups

variable {G : Type*} [Group G]

private def blocks (x y : G) : List Bool → G
  | [] => 1
  | a :: w => blocks x y w * (y ^ (if a then 2 else 1 : ℕ) * x)

private theorem central_blocks (x y : G) (hy : y ^ 3 = x ^ 2) (w : List Bool) :
    Commute (x ^ 2) (blocks x y w) := by
  have cy : Commute (x ^ 2) y := hy ▸ Commute.pow_self y 3
  induction w with
  | nil => exact Commute.one_right _
  | cons a w ih => exact ih.mul_right ((cy.pow_right _).mul_right (Commute.pow_self x 2))

private theorem normal_form (x y : G) (hx : x ^ 4 = 1) (hy : y ^ 3 = x ^ 2)
    {g : G} (hg : g ∈ Subgroup.closure {x, y}) :
    ∃ (b : ℕ) (w : List Bool) (d : ℕ), d < 3 ∧ g = x ^ b * blocks x y w * y ^ d := by
  have hf (a : G) (ha : a ∈ ({x, y} : Set G)) : IsOfFinOrder a := by
    rcases ha with rfl | (rfl : a = y)
    · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hx⟩
    · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, ?_⟩
      rw [show 6 = 3 * 2 by decide, pow_mul, hy, ← pow_mul, hx]
  have hm : g ∈ Submonoid.closure {x, y} := by
    rw [← Subgroup.closure_toSubmonoid_of_isOfFinOrder hf]
    exact hg
  clear hg
  induction hm using Submonoid.closure_induction_right with
  | one => exact ⟨0, [], 0, by decide, by simp [blocks]⟩
  | mul_right u _ a ha ih =>
    obtain ⟨b, w, d, hd, rfl⟩ := ih
    have shift (w : List Bool) (d : ℕ) :
        x ^ b * blocks x y w * y ^ d * x ^ 2 = x ^ (b + 2) * blocks x y w * y ^ d := by
      have cy : Commute (x ^ 2) y := hy ▸ Commute.pow_self y 3
      have hc := (central_blocks x y hy w).mul_right (cy.pow_right d)
      calc
        _ = x ^ b * ((blocks x y w * y ^ d) * x ^ 2) := by simp only [mul_assoc]
        _ = _ := by rw [← hc.eq, pow_add]; simp only [mul_assoc]
    rcases ha with ha | (ha : a = y)
    · change a = x at ha
      subst a
      interval_cases d
      · cases w with
        | nil => exact ⟨b + 1, [], 0, by decide, by simp [blocks, pow_succ]⟩
        | cons a w =>
          let m := if a then 2 else 1
          refine ⟨b + 2, w, m, by cases a <;> decide, ?_⟩
          simpa only [blocks, pow_zero, mul_one, sq, mul_assoc, m] using shift w m
      · exact ⟨b, false :: w, 0, by decide, by simp [blocks, mul_assoc]⟩
      · exact ⟨b, true :: w, 0, by decide, by simp [blocks, mul_assoc]⟩
    · subst a
      by_cases he : d + 1 = 3
      · refine ⟨b + 2, w, 0, by decide, ?_⟩
        rw [mul_assoc _ (y ^ d), ← pow_succ, he, hy]
        simpa only [pow_zero, mul_one] using shift w 0
      · exact ⟨b, w, d + 1, by omega, by rw [pow_succ, mul_assoc]⟩

private def weight (m : SL(2, ℤ)) (p q : ℤ) : ℤ :=
  |m.1 0 0 * p + m.1 0 1 * q| + |m.1 1 0 * p + m.1 1 1 * q|

private theorem weight_block (m : SL(2, ℤ)) (a : Bool) (p q : ℤ) :
    weight (m * ((T * S) ^ (if a then 2 else 1 : ℕ) * S)) p q =
      if a then weight m p (p + q) else weight m (p + q) q := by
  have h₁ : ((T * S) ^ 1 * S).val = !![-1, -1; 0, -1] := by decide
  have h₂ : ((T * S) ^ 2 * S).val = !![-1, 0; -1, -1] := by decide
  cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, weight, SpecialLinearGroup.coe_mul m,
    h₁, h₂, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  all_goals
    congr 1 <;> apply (abs_neg _).symm.trans <;> congr 1 <;> ring

private theorem weight_blocks (w : List Bool) (p q : ℤ) (hp : 0 < p) (hq : 0 < q) :
    p + q + w.length ≤ weight (blocks S (T * S) w) p q := by
  induction w generalizing p q with
  | nil => simp [blocks, weight, abs_of_pos hp, abs_of_pos hq]
  | cons a w ih =>
    rw [blocks, weight_block]
    cases a
    · have := ih (p + q) q (by omega) hq
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    · have := ih p (p + q) hp (by omega)
      simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega

private theorem reduce_four {x : G} (hx : x ^ 4 = 1) (b : ℕ) : x ^ b = x ^ (b % 4) := by
  conv_lhs => rw [← Nat.mod_add_div b 4, pow_add, pow_mul, hx, one_pow, mul_one]

private theorem map_blocks {H : Type*} [Group H] (f : G →* H) (x y : G) (w : List Bool) :
    f (blocks x y w) = blocks (f x) (f y) w := by
  induction w with
  | nil => exact map_one f
  | cons a w ih => simp only [blocks, map_mul, map_pow, ih]

/-- A word in the two lifts that projects to the identity is trivial. -/
private theorem lift_injective (f : G →* SL(2, ℤ)) (x y : G) (hx : x ^ 4 = 1) (hy : y ^ 3 = x ^ 2)
    (fx : f x = S) (fy : f y = T * S) {g : G} (hg : g ∈ Subgroup.closure {x, y})
    (h : f g = 1) : g = 1 := by
  obtain ⟨b, w, d, hd, rfl⟩ := normal_form x y hx hy hg
  rw [reduce_four hx b] at h ⊢
  generalize hb : b % 4 = c at h ⊢
  have hc : c < 4 := hb ▸ Nat.mod_lt _ (by decide)
  simp only [map_mul, map_pow, map_blocks, fx, fy] at h
  have e : blocks S (T * S) w = (S ^ c)⁻¹ * ((T * S) ^ d)⁻¹ := by
    calc
      _ = (S ^ c)⁻¹ * (S ^ c * blocks S (T * S) w * (T * S) ^ d) * ((T * S) ^ d)⁻¹ := by group
      _ = _ := by rw [h, mul_one]
  have lim : weight ((S ^ c)⁻¹ * ((T * S) ^ d)⁻¹) 1 1 ≤ 2 := by
    interval_cases c <;> interval_cases d <;> decide
  have hw := weight_blocks w 1 1 (by decide) (by decide)
  rw [e] at hw
  have : w.length = 0 := by omega
  obtain rfl := List.length_eq_zero_iff.mp this
  simp only [blocks, mul_one] at h ⊢
  interval_cases c <;> interval_cases d <;> first | exact absurd h (by decide) | simp

/-- The universal property of the presentation in Turaev II.3.9. -/
theorem existsUnique_hom (s t : G) (hs : s ^ 4 = 1) (ht : (t * s) ^ 3 = s ^ 2) :
    ∃! ρ : SL(2, ℤ) →* G, ρ S = s ∧ ρ T = t := by
  let x : SL(2, ℤ) × G := (S, s)
  let y : SL(2, ℤ) × G := (T * S, t * s)
  let H := Subgroup.closure ({x, y} : Set (SL(2, ℤ) × G))
  let p : H →* SL(2, ℤ) := (MonoidHom.fst _ _).comp H.subtype
  let q : H →* G := (MonoidHom.snd _ _).comp H.subtype
  have hx : x ^ 4 = 1 := Prod.ext (by decide : S ^ 4 = 1) hs
  have hy : y ^ 3 = x ^ 2 := Prod.ext (by decide : (T * S) ^ 3 = S ^ 2) ht
  let X : H := ⟨x, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let Y : H := ⟨y, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  have hi : Function.Injective p := by
    apply (injective_iff_map_eq_one _).mpr
    intro g h
    exact Subtype.ext (lift_injective (MonoidHom.fst _ _) x y hx hy rfl rfl g.property h)
  have ht' : p (Y * X⁻¹) = T := by change (T * S) * S⁻¹ = T; group
  have sur : Function.Surjective p := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators]
    apply (Subgroup.closure_le _).mpr
    rintro a (rfl | (rfl : a = T))
    · exact ⟨X, rfl⟩
    · exact ⟨Y * X⁻¹, ht'⟩
  let e := MulEquiv.ofBijective p ⟨hi, sur⟩
  let ρ := q.comp e.symm.toMonoidHom
  have eval (a : H) : ρ (p a) = q a := congrArg q (e.symm_apply_apply a)
  have hS : ρ S = s := eval X
  have hT : ρ T = t := by
    rw [← ht', eval]
    change t * s * s⁻¹ = t
    group
  refine ⟨ρ, ⟨hS, hT⟩, ?_⟩
  rintro σ ⟨h₁, h₂⟩
  apply MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators
  rintro a (rfl | (rfl : a = T))
  · exact h₁.trans hS.symm
  · exact h₂.trans hT.symm

end Turaev94.ModularPresentation
