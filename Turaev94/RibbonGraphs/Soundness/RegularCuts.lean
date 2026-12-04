/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse

/-!
# Cuts between consecutive events of a sliced projection

The open gap from the upper height of one event to the lower height of the
next misses every event, including the full vertical extent of each coupon.
At every height in this gap the whole core fiber has a regular left-to-right
enumeration.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- The whole height interval of an occurring event is interior to the slab. -/
theorem Event.height_interval_subset_interior (e : Event G) (he : e.Occurs) :
    Icc (e.lower D) (e.upper D) ⊆ Ioo 0 1 := by
  intro z hz
  cases e with
  | coupon q =>
    let F := D.frame q
    have hp : (F.left, F.depth, z) ∈ (G.surface.coupon q).support :=
      (D.flat q).1.symm ▸ (show picture (F.left, F.depth, z) ∈ F.rectangle ∧ F.depth = F.depth from
        ⟨⟨⟨le_rfl, F.width_pos.le⟩, hz⟩, rfl⟩)
    exact G.surface.coupon_interior q hp
  | crossing p q =>
    exact (le_antisymm hz.1 hz.2) ▸ G.surface.core_height_interior (D.interior_crossings p q he).1
  | minimum p | maximum p =>
    exact (le_antisymm hz.1 hz.2) ▸ G.surface.core_height_interior he.1

/-- Every core at a level outside all event intervals has nonzero height derivative. -/
theorem IsGeneric.regular_of_no_event_at_height (h : D.IsGeneric) {z : ℝ}
    (hz : ∀ e : Event G, e.Occurs → z ∉ Icc (e.lower D) (e.upper D))
    (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = z) :
    (G.surface.tangent p).2 ≠ 0 := by
  intro hcrit
  obtain hmin | hmax := h.critical_extremum p hcrit
  · exact hz (.minimum p) hmin ⟨hp.le, hp.ge⟩
  · exact hz (.maximum p) hmax ⟨hp.le, hp.ge⟩

/-- Crossing-free fibers have distinct horizontal coordinates. -/
theorem abscissa_injOn_of_no_event_at_height {z : ℝ}
    (hz : ∀ e : Event G, e.Occurs → z ∉ Icc (e.lower D) (e.upper D)) :
    InjOn (fun p : G.surface.CorePoint ↦ (G.surface.location p).1)
      {p | (G.surface.location p).2 = z} := by
  intro p hp q hq hx
  have heq := Prod.ext hx (hp.trans hq.symm)
  by_contra hne
  rcases lt_or_gt_of_ne (D.separated_depth p q hne heq) with h | h
  · exact hz (.crossing p q) ⟨heq, h⟩ ⟨hp.le, hp.ge⟩
  · exact hz (.crossing q p) ⟨heq.symm, h⟩ ⟨hq.le, hq.ge⟩

/-- A complete ordered cut through the entire diagram at an event-free height. -/
theorem IsGeneric.nonempty_cutContext_of_no_event_at_height (h : D.IsGeneric) {z : ℝ}
    (hz : ∀ e : Event G, e.Occurs → z ∉ Icc (e.lower D) (e.upper D)) :
    Nonempty (CutContext G z univ) :=
  h.nonempty_cutContext z univ
    (fun p hp _ ↦ h.regular_of_no_event_at_height hz p hp)
    (fun _ hp _ hq ↦ abscissa_injOn_of_no_event_at_height hz hp.1 hq.1)

namespace SlicedProjection

variable (d : D.SlicedProjection) {before after : List (Event G)} {a b : Event G}

/-- An open gap between neighbors misses the closed interval of every occurring event. -/
theorem not_mem_event_interval_of_between
    (hs : d.slices.events = before ++ a :: b :: after) {z : ℝ}
    (hz : z ∈ Ioo (a.upper D) (b.lower D)) (e : Event G) (he : e.Occurs) :
    z ∉ Icc (e.lower D) (e.upper D) := by
  have ord := d.ordered
  have mem := (d.complete e).mpr he
  rw [hs] at ord mem
  obtain ⟨_, tail, cross⟩ := List.pairwise_append.mp ord
  obtain ⟨_, later⟩ := List.pairwise_cons.mp tail
  rcases List.mem_append.mp mem with h | h
  · have lt := cross e h a List.mem_cons_self
    exact fun hit ↦ (lt.trans_le (a.lower_le_upper D) |>.trans hz.1).not_ge hit.2
  · rcases List.mem_cons.mp h with rfl | h
    · exact fun hit ↦ hz.1.not_ge hit.2
    rcases List.mem_cons.mp h with rfl | h
    · exact fun hit ↦ hz.2.not_ge hit.1
    · have lt := (List.pairwise_cons.mp later).1 e h
      exact fun hit ↦ (hz.2.trans_le (b.lower_le_upper D) |>.trans lt).not_ge hit.1

/-- A regular horizontal cut strictly separating two consecutive events. -/
theorem exists_cutContext_between (hs : d.slices.events = before ++ a :: b :: after) :
    ∃ z ∈ Ioo (a.upper D) (b.lower D), Nonempty (CutContext G z univ) := by
  have ord := d.ordered
  rw [hs] at ord
  have lt := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 b List.mem_cons_self
  obtain ⟨z, ha, hb⟩ := exists_between lt
  exact ⟨z, ⟨ha, hb⟩, d.generic.nonempty_cutContext_of_no_event_at_height
    (d.not_mem_event_interval_of_between hs ⟨ha, hb⟩)⟩

end SlicedProjection

end Turaev94.RibbonGraphs.StandardProjection
