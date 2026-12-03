/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.RegularSheets
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two inverse branches of a nondegenerate height minimum

On a sufficiently small closed interval the height derivative is strictly
increasing. The two monotone half intervals consequently contain exactly two
points over each nearby higher level and none over a lower level. Applying the
same statement to negative height gives the branches at a maximum. The real
parameter interval can also be used around a lift of the annular seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

/-- A positive second derivative gives monotone half intervals inside any
prescribed neighborhood of a critical parameter. -/
theorem exists_strictAntiOn_strictMonoOn_of_morse_min {h : ℝ → ℝ} {v : ℝ}
    (sm : ContDiff ℝ ∞ h) (crit : deriv h v = 0) (acc : 0 < deriv (deriv h) v)
    {U : Set ℝ} (near : U ∈ 𝓝 v) :
    ∃ a b, a < v ∧ v < b ∧ Icc a b ⊆ U ∧
      (∀ u ∈ Ico a v, deriv h u < 0) ∧ (∀ u ∈ Ioc v b, 0 < deriv h u) ∧
      StrictAntiOn h (Icc a v) ∧ StrictMonoOn h (Icc v b) := by
  have dsm := (contDiff_infty_iff_deriv.mp sm).2
  have pos := (dsm.continuous_deriv (by simp)).continuousAt.eventually
    (lt_mem_nhds acc)
  obtain ⟨δ,hδ,sub⟩ := (nhds_basis_Icc_pos v).mem_iff.mp (inter_mem near pos)
  let a := v - δ
  let b := v + δ
  have av : a < v := sub_lt_self _ hδ
  have vb : v < b := lt_add_of_pos_right _ hδ
  have inc : StrictMonoOn (deriv h) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) dsm.continuous.continuousOn
      (fun _ hu ↦ (sub (interior_subset hu)).2)
  have neg (u : ℝ) (hu : u ∈ Ico a v) : deriv h u < 0 := by
    rw [← crit]
    exact inc ⟨hu.1,hu.2.le.trans vb.le⟩ ⟨av.le,vb.le⟩ hu.2
  have pos' (u : ℝ) (hu : u ∈ Ioc v b) : 0 < deriv h u := by
    rw [← crit]
    exact inc ⟨av.le,vb.le⟩ ⟨av.le.trans hu.1.le,hu.2⟩ hu.1
  refine ⟨a,b,av,vb,fun _ hu ↦ (sub hu).1,neg,pos',?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc ..) sm.continuous.continuousOn
    rw [interior_Icc]
    exact fun u hu ↦ neg u ⟨hu.1.le,hu.2⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc ..) sm.continuous.continuousOn
    rw [interior_Icc]
    exact fun u hu ↦ pos' u ⟨hu.1,hu.2.le⟩

/-- Every sufficiently close higher level has exactly one preimage on each
side of the minimum. The description includes both interval endpoints. -/
theorem eventually_two_preimages_of_morse_branches {h : ℝ → ℝ} {a v b : ℝ}
    (av : a < v) (vb : v < b) (cont : Continuous h)
    (left : StrictAntiOn h (Icc a v)) (right : StrictMonoOn h (Icc v b)) :
    ∀ᶠ w in 𝓝[>] (h v), ∃ u ∈ Ico a v, ∃ t ∈ Ioc v b,
      h u = w ∧ h t = w ∧ ∀ y ∈ Icc a b, h y = w ↔ y = u ∨ y = t := by
  have ha := left (left_mem_Icc.mpr av.le) (right_mem_Icc.mpr av.le) av
  have hb := right (left_mem_Icc.mpr vb.le) (right_mem_Icc.mpr vb.le) vb
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha hb)] with w hw
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' av.le cont.continuousOn
    (show w ∈ Icc (h v) (h a) from ⟨hw.1.le,hw.2.le.trans (min_le_left ..)⟩)
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc vb.le cont.continuousOn
    (show w ∈ Icc (h v) (h b) from ⟨hw.1.le,hw.2.le.trans (min_le_right ..)⟩)
  refine ⟨u,⟨hu.1,hu.2.lt_of_ne (fun e ↦ hw.1.ne (e ▸ eu))⟩,t,
    ⟨ht.1.lt_of_ne (fun e ↦ hw.1.ne (e.symm ▸ et)),ht.2⟩,eu,et,?_⟩
  intro y hy
  constructor
  · intro ey
    rcases le_total y v with le | ge
    · exact Or.inl (left.injOn ⟨hy.1,le⟩ hu (ey.trans eu.symm))
    · exact Or.inr (right.injOn ⟨ge,hy.2⟩ ht (ey.trans et.symm))
  · rintro (rfl | rfl) <;> assumption

/-- The opposite open half-line misses the entire parameter interval. -/
theorem le_height_of_morse_branches {h : ℝ → ℝ} {a v b : ℝ}
    (av : a ≤ v) (vb : v ≤ b) (left : StrictAntiOn h (Icc a v))
    (right : StrictMonoOn h (Icc v b)) {y : ℝ} (hy : y ∈ Icc a b) : h v ≤ h y := by
  rcases le_total y v with le | ge
  · exact left.antitoneOn ⟨hy.1,le⟩ ⟨av,le_rfl⟩ le
  · exact right.monotoneOn ⟨le_rfl,vb⟩ ⟨ge,hy.2⟩ ge

end Turaev94.RibbonGraphs
