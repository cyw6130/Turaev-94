/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainPatch

/-!
# Finite and periodic tables of strip charts

An open chain extends its endpoint charts past the ends. A closed chain repeats
its charts periodically, including the join from its last strip to its first.
Both tables give globally smooth extensions of the chart on the square.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StripChain

open Set Filter Function
open scoped Topology ContDiff

/-- Consecutive charts in inward coordinates at a cut. -/
def Matched (P Q : SmoothPatch) : Prop :=
  ∀ x : ℝ, (fun p : ℝ × ℝ ↦ P.param (p.1,p.2+1)) =ᶠ[𝓝 (x,0)] Q.param

/-- The successor relation on an open or cyclic table of `n` strips. -/
def Next {n : ℕ} (cyclic : Prop) (i j : Fin n) : Prop :=
  j.val = i.val+1 ∨ cyclic ∧ i.val+1 = n ∧ j.val = 0

private def clampIndex {n : ℕ} (hn : 0 < n) (j : ℤ) : Fin n :=
  ⟨min j.toNat (n-1),by have := min_le_right j.toNat (n-1); omega⟩

private theorem clampIndex_cast {n : ℕ} (hn : 0 < n) (i : Fin n) :
    clampIndex hn i.val = i := by
  apply Fin.ext
  simp only [clampIndex,Int.toNat_natCast]
  omega

private def cyclicIndex {n : ℕ} (hn : 0 < n) (j : ℤ) : Fin n :=
  ⟨(j % n).toNat,by
    have := Int.emod_lt_of_pos j (show (0:ℤ) < n by exact_mod_cast hn)
    omega⟩

private theorem cyclicIndex_cast {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cyclicIndex hn i.val = i := by
  apply Fin.ext
  change ((i.val:ℤ) % n).toNat = i.val
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt),Int.toNat_natCast]

private theorem cyclicIndex_next {n : ℕ} (hn : 0 < n) (j : ℤ) :
    Next True (cyclicIndex hn j) (cyclicIndex hn (j+1)) := by
  have hp : (0:ℤ) < n := by exact_mod_cast hn
  have hlo := Int.emod_nonneg j hp.ne'
  have hhi := Int.emod_lt_of_pos j hp
  simp only [Next,cyclicIndex,Fin.val_mk]
  rw [← Int.emod_add_emod]
  by_cases h : j % n + 1 < n
  · rw [Int.emod_eq_of_lt (by omega) h]
    exact Or.inl (by omega)
  · rw [show j % n + 1 = n by omega,Int.emod_self]
    exact Or.inr ⟨trivial,by omega,by simp⟩

private theorem translate_match {P Q : SmoothPatch} (h : Matched P Q) (j : ℤ) (x : ℝ) :
    (fun p : ℝ × ℝ ↦ P.param (p.1,p.2-j)) =ᶠ[𝓝 (x,(j:ℝ)+1)]
      fun p ↦ Q.param (p.1,p.2-(j+1:ℤ)) := by
  let f (p : ℝ × ℝ) := (p.1,p.2-(j+1:ℤ))
  have mov : Tendsto f (𝓝 (x,(j:ℝ)+1)) (𝓝 (x,0)) := by
    have hc : Continuous f := continuous_fst.prodMk (continuous_snd.sub continuous_const)
    simpa [f,ContinuousAt] using hc.continuousAt (x := (x,(j:ℝ)+1))
  filter_upwards [(h x).comp_tendsto mov] with q hq
  simpa [f,Function.comp_def,Int.cast_add,sub_add] using hq

/-- Extend a finite chart table to integer indices, clamping the longitudinal
coordinate for an open chain and repeating the pieces for a closed chain. -/
theorem exists_chart_table {n : ℕ} (hn : 0 < n) (cyclic : Prop) (P : Fin n → SmoothPatch)
    (hm : ∀ i j, Next cyclic i j → Matched (P i) (P j)) :
    ∃ F : ℤ → ℝ × ℝ → Space, (∀ j, ContDiff ℝ ∞ (F j)) ∧ Compatible F ∧
      (∀ i : Fin n, F i.val = (P i).param) ∧ (cyclic → Periodic F n) := by
  classical
  by_cases hc : cyclic
  · let F (j : ℤ) := (P (cyclicIndex hn j)).param
    refine ⟨F,fun j ↦ (P _).smooth,fun j x ↦ ?_,fun i ↦ by simp [F,cyclicIndex_cast],?_⟩
    · apply translate_match
      obtain h|⟨_,h₁,h₂⟩ := cyclicIndex_next hn j
      · exact hm _ _ (Or.inl h)
      · exact hm _ _ (Or.inr ⟨hc,h₁,h₂⟩)
    · intro _ j
      simp [F,cyclicIndex]
  · let idx := clampIndex hn
    let F (j : ℤ) (p : ℝ × ℝ) := (P (idx j)).param (p.1,p.2+j-(idx j).val)
    have chart (j : ℤ) (p : ℝ × ℝ) : chartAt F j p =
        (P (idx j)).param (p.1,p.2-(idx j).val) := by simp [chartAt,F]
    refine ⟨F,fun j ↦ (P _).smooth.comp (contDiff_fst.prodMk
      ((contDiff_snd.add contDiff_const).sub contDiff_const)),?_,?_,fun h ↦ (hc h).elim⟩
    · intro j x
      by_cases eq : idx j = idx (j+1)
      · exact Eventually.of_forall fun p ↦ by rw [chart,chart,eq]
      · have inside : 0 ≤ j ∧ j+1 < n := by
          by_contra! bad
          apply eq
          apply Fin.ext
          simp only [idx,clampIndex]
          by_cases hj : j < 0 <;> omega
        have v₀ : ((idx j).val : ℤ) = j := by simp only [idx,clampIndex]; omega
        have v₁ : ((idx (j+1)).val : ℤ) = j+1 := by simp only [idx,clampIndex]; omega
        have m := translate_match (hm (idx j) (idx (j+1)) (Or.inl (by omega))) j x
        have r₀ : ((idx j).val : ℝ) = j := by exact_mod_cast v₀
        have r₁ : ((idx (j+1)).val : ℝ) = ((j+1:ℤ) : ℝ) := by exact_mod_cast v₁
        filter_upwards [m] with p hp
        simpa only [chart,r₀,r₁] using hp
    · intro i
      funext p
      simp [F,idx,clampIndex_cast]

end Turaev94.RibbonGraphs.StripChain
