/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.HeightMarkers
public import Turaev94.RibbonGraphs.StripReconstruction.SlicingTransport
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightSlicing
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices
import Mathlib.Data.Finset.Sort

/-!
# Moving a regular cut to the stacking plane

Match the marked height and all event endpoints and centers by one increasing
smooth change of height. Its values at the marks agree with a single affine
map, so coupon centers and midpoints between consecutive events are transported
exactly. A standard product collar survives on an open interval about the new cut.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection HeightShift

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Move an interior height to the midplane while transporting the literal sliced word
and the extents of all events, including coupons on either side of the cut. -/
theorem StandardProjection.SlicedProjection.exists_retimed_midplane (d : D.SlicedProjection)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ (I : Deformation) (v : (I.projection G D).SlicedProjection), I.heightMap c = 1/2 ∧
      v.realization = d.realization ∧ v.readWord = d.readWord ∧
      v.eventExtents = d.eventExtents.map (fun p ↦ ((1+p.1-c)/2, (1+p.2-c)/2)) := by
  classical
  let f (z : ℝ) := (1+z-c)/2
  have mono : StrictMono f := fun x y h ↦ by dsimp [f]; linarith only [h]
  have inside {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : f z ∈ Ioo 0 1 := by
    dsimp only [f, mem_Ioo]
    constructor <;> linarith only [hc.1, hc.2, hz.1, hz.2]
  let marks (e : Event G) := [e.lower D, (e.lower D + e.upper D)/2, e.upper D]
  let xs := (c :: d.slices.events.flatMap marks).toFinset.sort (· ≤ ·)
  have mem {z : ℝ} : z ∈ xs ↔ z = c ∨ ∃ e ∈ d.slices.events, z ∈ marks e := by
    simp only [xs, Finset.mem_sort, List.mem_toFinset, List.mem_cons, List.mem_flatMap]
  have bounds (z) (hz : z ∈ xs) : z ∈ Ioo (0 : ℝ) 1 := by
    rcases mem.mp hz with rfl | ⟨e, he, hm⟩
    · exact hc
    obtain ⟨hl, hu⟩ := e.heights_interior D ((d.complete e).mp he)
    simp only [marks, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hl
    · constructor <;> linarith only [hl.1, hl.2, hu.1, hu.2]
    · exact hu
  have sorted : xs.Pairwise (· < ·) := Finset.sortedLT_sort _ |>.pairwise
  obtain ⟨I, eq, _⟩ := exists_deformation_matching_heights (l := 0) (r := 1) le_rfl le_rfl
    (xs := xs) (ys := xs.map f) (List.length_map ..).symm sorted
    (List.pairwise_map.mpr (sorted.imp (fun h ↦ mono h))) bounds
    (fun _ hw ↦ by obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw; exact inside (bounds z hz))
  have hit := List.map_inj_left.mp eq
  have levels (e : Event G) (he : e ∈ d.slices.events) :
      I.heightMap (e.lower D) = f (e.lower D) ∧
      I.heightMap ((e.lower D+e.upper D)/2) = f ((e.lower D+e.upper D)/2) ∧
      I.heightMap (e.upper D) = f (e.upper D) := by
    refine ⟨hit _ (mem.mpr (.inr ⟨e,he,?_⟩)),hit _ (mem.mpr (.inr ⟨e,he,?_⟩)),
      hit _ (mem.mpr (.inr ⟨e,he,?_⟩))⟩ <;> simp [marks]
  have centers : I.PreservesCouponCenters G D := by
    intro q
    have h := levels (.coupon q) ((d.complete _).mpr trivial)
    dsimp only [Event.lower, Event.upper] at h
    rw [h.2.1, h.1, h.2.2]
    dsimp only [f]
    ring
  obtain ⟨v, events, word⟩ := I.exists_slicing G D centers d
  refine ⟨I,v, (hit _ (mem.mpr (.inl rfl))).trans (by dsimp [f]; ring),
    (I.ambientIsotopic_mapColoredSurface G I.collared).isotopyClass_eq.symm,word,?_⟩
  simp only [SlicedProjection.eventExtents, events, List.map_map]
  apply List.map_congr_left
  intro e he
  exact Prod.ext ((I.event_lower G D e).trans (levels e he).1)
    ((I.event_upper G D e).trans (levels e he).2.2)

/-- A change of height transports the entire standard cross-section, including its endpoints. -/
theorem HeightShift.Deformation.standard_section (I : Deformation) {z : ℝ} {n : ℕ}
    (h : {p ∈ G.surface.support | p.2.2 = z} = ⋃ j : Fin n, standardInterval j z) :
    {p ∈ (I.graph G).surface.support | p.2.2 = I.heightMap z} =
      ⋃ j : Fin n, standardInterval j (I.heightMap z) := by
  have support : (I.graph G).surface.support = I.endpoint '' G.surface.support :=
    I.mapPieces_support G.surface
  ext p
  constructor
  · rintro ⟨hp, height⟩
    obtain ⟨q,hq,rfl⟩ := support ▸ hp
    rw [I.endpoint_eq] at height ⊢
    have hz : q.2.2 = z := I.strictMono.injective height
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h ▸ (show q ∈ {q ∈ G.surface.support | q.2.2 = z} from ⟨hq,hz⟩))
    exact mem_iUnion.mpr ⟨j,hj.1,hj.2.1,height⟩
  · intro hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    let q : Space := (p.1,p.2.1,z)
    have mem : q ∈ ⋃ j : Fin n, standardInterval j z :=
      mem_iUnion.mpr ⟨j,hj.1,hj.2.1,rfl⟩
    have src : q ∈ {q ∈ G.surface.support | q.2.2 = z} := h.symm ▸ mem
    refine ⟨support.symm ▸ ⟨q,src.1,?_⟩,hj.2.2⟩
    exact (I.endpoint_eq _).trans (Prod.ext rfl (Prod.ext rfl hj.2.2.symm))

/-- A two-sided product collar remains a product collar after retiming. -/
theorem HeightShift.Deformation.exists_standard_collar (I : Deformation) {c η : ℝ} {n : ℕ}
    (pos : 0 < η) (sections : ∀ z, |z-c| ≤ η →
      {p ∈ G.surface.support | p.2.2 = z} = ⋃ j : Fin n, standardInterval j z) :
    ∃ ε > 0, ∀ z, |z-I.heightMap c| ≤ ε →
      {p ∈ (I.graph G).surface.support | p.2.2 = z} = ⋃ j : Fin n, standardInterval j z := by
  let f := I.heightMap
  let ε := min (f c - f (c-η)) (f (c+η) - f c)
  have low := I.strictMono (sub_lt_self c pos)
  have high := I.strictMono (lt_add_of_pos_right c pos)
  refine ⟨ε, lt_min (sub_pos.mpr low) (sub_pos.mpr high), fun z hz ↦ ?_⟩
  obtain ⟨l,u⟩ := abs_le.mp hz
  have range : z ∈ Icc (f (c-η)) (f (c+η)) := by
    change -ε ≤ z-f c at l
    change z-f c ≤ ε at u
    have a : ε ≤ f c - f (c-η) := min_le_left ..
    have b : ε ≤ f (c+η) - f c := min_le_right ..
    constructor <;> linarith only [l,u,a,b]
  obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc (show c-η ≤ c+η by linarith only [pos])
    I.smooth_heightMap.continuous.continuousOn range
  apply I.standard_section
  apply sections
  exact abs_le.mpr ⟨by linarith only [hw.1], by linarith only [hw.2]⟩

end Turaev94.RibbonGraphs
