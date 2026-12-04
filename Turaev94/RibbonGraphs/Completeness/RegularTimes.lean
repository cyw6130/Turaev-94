/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Regular sampling times for a finite movie

Choose one point in every gap between consecutive exceptional times, with the original
endpoints as the first and last samples. Each open subinterval then contains precisely one
exceptional time. A movie without exceptional times has the single interval from zero to one.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set

/-- Subdivide the unit interval at regular times only. Every exceptional time belongs to
the interior of exactly one subinterval and every subinterval contains at most one. -/
theorem exists_regular_time_partition (B : Finset ℝ) (hB : ∀ t ∈ B, t ∈ Ioo (0 : ℝ) 1) :
    ∃ (N : ℕ) (τ : Fin (N+1) → ℝ), N = max 1 B.card ∧ StrictMono τ ∧
      τ 0 = 0 ∧ τ (Fin.last N) = 1 ∧ (∀ j, τ j ∉ B) ∧
      ∀ i : Fin N, (Ioo (τ i.castSucc) (τ i.succ) ∩ (B : Set ℝ)).ncard =
        if B.Nonempty then 1 else 0 := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | nonempty
  · refine ⟨1, fun i ↦ (i.val : ℝ), by simp, ?_, by simp, ?_, by simp, by simp⟩
    · intro i j lt
      change (i.val : ℝ) < (j.val : ℝ)
      exact_mod_cast (show i.val < j.val from lt)
    · norm_num [Fin.last]
  let n := B.card
  have pos : 0 < n := Finset.card_pos.mpr nonempty
  let s : Fin n ↪o ℝ := B.orderEmbOfFin rfl
  have inside (i : Fin n) := hB (s i) (B.orderEmbOfFin_mem rfl i)
  let τ (j : Fin (n+1)) : ℝ := if h : j.val = 0 then 0 else if k : j.val = n then 1
    else (s ⟨j.val-1, by omega⟩ + s ⟨j.val, by omega⟩)/2
  have first : τ 0 = 0 := by simp [τ]
  have last : τ (Fin.last n) = 1 := by simp [τ, pos.ne']
  have interleave (i : Fin n) : τ i.castSucc < s i ∧ s i < τ i.succ := by
    constructor
    · by_cases e : i.val = 0
      · simpa only [τ, Fin.val_castSucc, dite_eq_left e] using (inside i).1
      · simp only [τ, Fin.val_castSucc, dite_eq_right e, dite_eq_right i.isLt.ne]
        have lt := s.strictMono (show (⟨i.val-1, by omega⟩ : Fin n) < i by
          change i.val-1 < i.val; omega)
        linarith only [lt]
    · by_cases e : i.val+1 = n
      · simpa only [τ, Fin.val_succ, dite_eq_right (Nat.succ_ne_zero _), dite_eq_left e] using (inside i).2
      · simp only [τ, Fin.val_succ, dite_eq_right (Nat.succ_ne_zero _), dite_eq_right e, Nat.add_one_sub_one]
        have lt := s.strictMono (show i < (⟨i.val+1, by omega⟩ : Fin n) from Nat.lt_succ_self _)
        linarith only [lt]
  have mono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (interleave i).1.trans (interleave i).2
  have before {i : Fin n} {j : Fin (n+1)} (h : i.val < j.val) : s i < τ j :=
    (interleave i).2.trans_le (mono.monotone (show i.succ ≤ j from h))
  have after {i : Fin n} {j : Fin (n+1)} (h : j.val ≤ i.val) : τ j < s i :=
    (mono.monotone (show j ≤ i.castSucc from h)).trans_lt (interleave i).1
  have enum {x : ℝ} (hx : x ∈ B) : ∃ i, s i = x := by
    change x ∈ range (B.orderEmbOfFin rfl)
    rwa [B.range_orderEmbOfFin]
  refine ⟨n,τ, (max_eq_right pos).symm,mono,first,last, ?_, ?_⟩
  · intro j h
    obtain ⟨i,e⟩ := enum h
    exact (lt_or_ge i.val j.val).elim (fun lt ↦ (before lt).ne e) (fun le ↦ (after le).ne e.symm)
  · intro i
    have singleton : Ioo (τ i.castSucc) (τ i.succ) ∩ (B : Set ℝ) = {s i} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
      swap
      · exact ⟨interleave i,B.orderEmbOfFin_mem rfl i⟩
      rintro x ⟨hx,mem⟩
      obtain ⟨j,rfl⟩ := enum mem
      rcases lt_trichotomy j i with h | rfl | h
      · exact ((before (j := i.castSucc) h).asymm hx.1).elim
      · rfl
      · exact ((after (j := i.succ) h).asymm hx.2).elim
    simp only [singleton, Set.ncard_singleton, ite_eq_left nonempty]

end Turaev94.RibbonGraphs.StandardProjection
