/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Concatenation of strip charts

Give each consecutive strip one unit of the longitudinal coordinate. Agreement
of neighboring chart germs then gives a smooth map on the entire parameter
plane, including at every cut of a periodically repeated family.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

namespace StripChain

/-- Express the chart of the `j`th strip in the longitudinal coordinate of the chain. -/
def chartAt (F : ℤ → ℝ × ℝ → Space) (j : ℤ) (p : ℝ × ℝ) : Space :=
  F j (p.1, p.2 - j)

/-- Follow successive strip charts, switching at integer longitudinal coordinates. -/
noncomputable def param (F : ℤ → ℝ × ℝ → Space) (p : ℝ × ℝ) : Space :=
  chartAt F ⌊p.2⌋ p

/-- Adjacent charts describe the same parametrization in a neighborhood of their cut. -/
def Compatible (F : ℤ → ℝ × ℝ → Space) : Prop :=
  ∀ (j : ℤ) (x : ℝ), chartAt F j =ᶠ[𝓝 (x,(j : ℝ)+1)] chartAt F (j+1)

private theorem param_eq_of_mem_Ico {F : ℤ → ℝ × ℝ → Space} {j : ℤ} {p : ℝ × ℝ}
    (hp : p.2 ∈ Ico (j : ℝ) (j+1)) : param F p = chartAt F j p := by
  rw [param, Int.floor_eq_iff.mpr hp]

private theorem param_eventuallyEq_left_endpoint {F : ℤ → ℝ × ℝ → Space}
    (h : Compatible F) (j : ℤ) (x : ℝ) :
    param F =ᶠ[𝓝 (x,(j : ℝ))] chartAt F j := by
  have seam := h (j-1) x
  simp only [Int.cast_sub, Int.cast_one, sub_add_cancel] at seam
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,(j : ℝ)), p.2 ∈ Ioo ((j : ℝ)-1) (j+1) :=
    continuous_snd.continuousAt (Ioo_mem_nhds (by simp) (by simp))
  filter_upwards [near,seam] with p hp hs
  by_cases hj : (j : ℝ) ≤ p.2
  · exact param_eq_of_mem_Ico ⟨hj,hp.2⟩
  · apply Eq.trans _ hs
    apply param_eq_of_mem_Ico
    simpa only [Int.cast_sub,Int.cast_one,sub_add_cancel, mem_Ico] using
      And.intro hp.1.le (lt_of_not_ge hj)

/-- On each closed strip the concatenation agrees locally with its chart, up to and
including both cuts. Thus either incident chart computes every derivative at a cut. -/
theorem param_eventuallyEq_chartAt {F : ℤ → ℝ × ℝ → Space} (h : Compatible F)
    {p : ℝ × ℝ} {j : ℤ} (hp : p.2 ∈ Icc (j : ℝ) (j+1)) :
    param F =ᶠ[𝓝 p] chartAt F j := by
  obtain ⟨x,t⟩ := p
  change (j : ℝ) ≤ t ∧ t ≤ j+1 at hp
  rcases hp.1.eq_or_lt with rfl|hlo
  · exact param_eventuallyEq_left_endpoint h j x
  rcases hp.2.lt_or_eq with hhi|rfl
  · have near : ∀ᶠ q : ℝ × ℝ in 𝓝 (x,t), q.2 ∈ Ioo (j : ℝ) (j+1) :=
      continuous_snd.continuousAt (Ioo_mem_nhds hlo hhi)
    exact near.mono fun _ hq ↦ param_eq_of_mem_Ico ⟨hq.1.le,hq.2⟩
  · have next := param_eventuallyEq_left_endpoint h (j+1) x
    rw [Int.cast_add,Int.cast_one] at next
    exact next.trans (h j x).symm

theorem contDiff_param {F : ℤ → ℝ × ℝ → Space} (hs : ∀ j, ContDiff ℝ ∞ (F j))
    (h : Compatible F) : ContDiff ℝ ∞ (param F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hp : p.2 ∈ Icc (↑⌊p.2⌋ : ℝ) (↑⌊p.2⌋ + 1) :=
    ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  apply ContDiffAt.congr_of_eventuallyEq _ (param_eventuallyEq_chartAt h hp)
  exact ((hs _).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).contDiffAt

/-- A periodically repeated list of strips gives a periodic parametrization in the
longitudinal coordinate, even when the argument is outside the fundamental domain. -/
theorem periodic_param {F : ℤ → ℝ × ℝ → Space} {n : ℤ} (h : Function.Periodic F n) (x : ℝ) :
    Function.Periodic (fun t ↦ param F (x,t)) (n : ℝ) := by
  intro t
  simp only [param, chartAt, Int.floor_add_intCast, Int.cast_add]
  rw [h ⌊t⌋, show t + n - (↑⌊t⌋ + n) = t - ↑⌊t⌋ by ring]

end StripChain

end Turaev94.RibbonGraphs
