/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.RegularCuts
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices

/-!
# The regular levels of a complete slicing

Use the midpoint of each open gap between successive event intervals. The
indices give the same order as height, including when there are fewer than
two events and the family of internal cuts is empty.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.SlicedProjection

open Set CategoryTheory Function

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
  (d : D.SlicedProjection)

/-- Index of the gap immediately above an event with a successor. -/
abbrev CutIndex := Fin (d.slices.events.length - 1)

/-- Open vertical interval separating the two adjacent events. -/
noncomputable def cutGap (i : d.CutIndex) : Set ℝ :=
  Ioo ((d.slices.events[i.val]'(by have := i.isLt; omega)).upper D)
      ((d.slices.events[i.val + 1]'(by have := i.isLt; omega)).lower D)

/-- The chosen regular height in an internal gap of the slicing. -/
noncomputable def cutHeight (i : d.CutIndex) : ℝ :=
  ((d.slices.events[i.val]'(by have := i.isLt; omega)).upper D +
    (d.slices.events[i.val + 1]'(by have := i.isLt; omega)).lower D) / 2

theorem cutHeight_mem_cutGap (i : d.CutIndex) : d.cutHeight i ∈ d.cutGap i := by
  have hi := i.isLt
  have h := List.pairwise_iff_getElem.mp d.ordered i.val (i.val + 1)
    (by omega) (by omega) (Nat.lt_succ_self _)
  exact ⟨left_lt_add_div_two.mpr h, add_div_two_lt_right.mpr h⟩

theorem cutGap_subset_interior (i : d.CutIndex) : d.cutGap i ⊆ Ioo 0 1 := by
  have hi := i.isLt
  let a := d.slices.events[i.val]'(by omega)
  let b := d.slices.events[i.val + 1]'(by omega)
  have occurs (j : Nat) (hj : j < d.slices.events.length) : d.slices.events[j].Occurs :=
    (d.complete _).mp (List.getElem_mem hj)
  have ha := a.height_interval_subset_interior (occurs _ _) (right_mem_Icc.mpr (a.lower_le_upper D))
  have hb := b.height_interval_subset_interior (occurs _ _) (left_mem_Icc.mpr (b.lower_le_upper D))
  intro z hz
  exact ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩

theorem not_mem_event_interval_of_mem_cutGap (i : d.CutIndex) {z : ℝ} (hz : z ∈ d.cutGap i)
    (e : Event G) (he : e.Occurs) : z ∉ Icc (e.lower D) (e.upper D) := by
  have hi := i.isLt
  apply d.not_mem_event_interval_of_between (before := d.slices.events.take i.val)
    (after := d.slices.events.drop (i.val + 2)) _ hz e he
  rw [List.getElem_cons_drop (by omega), List.getElem_cons_drop (by omega), List.take_append_drop]

/-- The entire core fiber at each chosen cut, ordered from left to right. -/
theorem nonempty_cutContext_cutHeight (i : d.CutIndex) :
    Nonempty (CutContext G (d.cutHeight i) univ) :=
  d.generic.nonempty_cutContext_of_no_event_at_height
    (d.not_mem_event_interval_of_mem_cutGap i (d.cutHeight_mem_cutGap i))

private theorem gap_lt_gap {i j : d.CutIndex} (hij : i < j) {x y : ℝ}
    (hx : x ∈ d.cutGap i) (hy : y ∈ d.cutGap j) : x < y := by
  have hi := i.isLt
  have hj := j.isLt
  change i.val < j.val at hij
  let a := d.slices.events[i.val + 1]'(by omega)
  let b := d.slices.events[j.val]'(by omega)
  have h : a.lower D ≤ b.upper D := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with eq | lt
    · have same : a = b := by unfold a b; congr 1
      exact same ▸ b.lower_le_upper D
    · exact (a.lower_le_upper D).trans ((List.pairwise_iff_getElem.mp d.ordered
        _ _ (by omega) (by omega) lt).le.trans (b.lower_le_upper D))
  exact hx.2.trans_le h |>.trans hy.1

theorem strictMono_cutHeight : StrictMono d.cutHeight := fun i j hij ↦
  d.gap_lt_gap hij (d.cutHeight_mem_cutGap i) (d.cutHeight_mem_cutGap j)

theorem pairwise_disjoint_cutGap : Pairwise (Disjoint on d.cutGap) := by
  intro i j ne
  apply disjoint_left.mpr
  intro z hi hj
  rcases lt_or_gt_of_ne ne with h | h
  · exact (lt_irrefl z) (d.gap_lt_gap h hi hj)
  · exact (lt_irrefl z) (d.gap_lt_gap h hj hi)

end Turaev94.RibbonGraphs.StandardProjection.SlicedProjection
