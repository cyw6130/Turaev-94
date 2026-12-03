/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CutEvolution
import Turaev94.RibbonGraphs.ProjectionProofs.BoundaryCuts

/-!
# Cuts before the first event and after the last event

On an event-free interval adjoining a boundary plane the ordered cut reads the
boundary word throughout the interval. If the entire projection is event-free,
the two boundary words coincide and the empty sequence gives a complete slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Filter Set
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Agreement with the input word up to the first event of a generic projection. -/
theorem IsGeneric.colors_eq_input_of_no_event_below (h : D.IsGeneric) {z : ℝ}
    (hz : z ∈ Ioo 0 1)
    (free : ∀ w ∈ Ioc 0 z, ∀ e : Event G, e.Occurs → w ∉ Icc (e.lower D) (e.upper D))
    (L : CutContext G z univ) : L.colors = s := by
  have near := eventually_nhdsWithin_iff.mp (eventually_exists_cutContext_boundary G .bottom)
  have sample : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioo 0 z ∧ ∃ M : CutContext G w univ, M.colors = s := by
    filter_upwards [Ioo_mem_nhdsGT hz.1, near.filter_mono nhdsWithin_le_nhds] with w hw hm
    exact ⟨hw,hm ⟨hw.1.le, (hw.2.trans hz.2).le⟩⟩
  obtain ⟨w,hw,M,hM⟩ := sample.exists
  exact (h.colors_eq_of_no_event hw.2.le hw.1 hz.2
    (fun _ hu ↦ free _ ⟨hw.1.trans_le hu.1,hu.2⟩) M L).symm.trans hM

/-- Agreement with the output word from the last event to the upper boundary. -/
theorem IsGeneric.colors_eq_output_of_no_event_above (h : D.IsGeneric) {z : ℝ}
    (hz : z ∈ Ioo 0 1)
    (free : ∀ w ∈ Ico z 1, ∀ e : Event G, e.Occurs → w ∉ Icc (e.lower D) (e.upper D))
    (L : CutContext G z univ) : L.colors = t := by
  have near := eventually_nhdsWithin_iff.mp (eventually_exists_cutContext_boundary G .top)
  have sample : ∀ᶠ w in 𝓝[<] (1 : ℝ), w ∈ Ioo z 1 ∧ ∃ M : CutContext G w univ, M.colors = t := by
    filter_upwards [Ioo_mem_nhdsLT hz.2, near.filter_mono nhdsWithin_le_nhds] with w hw hm
    exact ⟨hw,hm ⟨(hz.1.trans hw.1).le,hw.2.le⟩⟩
  obtain ⟨w,hw,M,hM⟩ := sample.exists
  exact (h.colors_eq_of_no_event hw.1.le hz.1 hw.2
    (fun _ hu ↦ free _ ⟨hu.1,hu.2.trans_lt hw.2⟩) L M).trans hM

/-- An arbitrary generic projection with no singular events has a complete empty slicing. -/
theorem IsGeneric.exists_slicedProjection_of_no_event (h : D.IsGeneric)
    (free : ∀ e : Event G, ¬e.Occurs) :
    ∃ d : D.SlicedProjection, d.slices.events = [] := by
  have atHeight (w : ℝ) (e : Event G) (he : e.Occurs) : w ∉ Icc (e.lower D) (e.upper D) :=
    (free e he).elim
  have half : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨L⟩ := h.nonempty_cutContext_of_no_event (atHeight (1/2))
  have low := h.colors_eq_input_of_no_event_below half (fun w _ ↦ atHeight w) L
  have high := h.colors_eq_output_of_no_event_above half (fun w _ ↦ atHeight w) L
  obtain rfl : s = t := low.symm.trans high
  exact ⟨⟨h,.vertical s,fun e ↦ iff_of_false List.not_mem_nil (free e),.nil⟩,rfl⟩

end Turaev94.RibbonGraphs.StandardProjection
