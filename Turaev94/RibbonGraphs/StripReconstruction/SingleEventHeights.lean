/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.HeightMarkers
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightSlicing
import Turaev94.RibbonGraphs.Soundness.RegularCuts
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices

/-!
# Normalization of the heights in a single-event strip

An interior point event can be moved to any interior height. For a coupon,
move both bases and their midpoint. The same motion transports the cut
contexts, the complete slicing and its literal word.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.SlicedProjection

open Set CategoryTheory HeightShift

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem exists_deformation_of_endpoints {a b c e : ℝ}
    (ha : 0 < a) (hb : b < 1) (hc : 0 < c) (he : e < 1)
    (hab : a ≤ b) (hce : c ≤ e) (point : a = b ↔ c = e) :
    ∃ I : Deformation, I.heightMap a = c ∧ I.heightMap b = e ∧
      I.heightMap ((a+b)/2) = (c+e)/2 := by
  rcases hab.eq_or_lt with same | strict
  · obtain rfl := point.mp same
    subst b
    obtain ⟨I, hm, _⟩ := exists_deformation_at_height le_rfl le_rfl ⟨ha,hb⟩ ⟨hc,he⟩
    exact ⟨I,hm,hm,by simpa only [add_self_div_two] using hm⟩
  · have lt := hce.lt_of_ne (fun h ↦ strict.ne (point.mpr h))
    have ordered {x y : ℝ} (h : x < y) : [x,(x+y)/2,y].Pairwise (· < ·) := by
      simp [List.pairwise_cons, h, left_lt_add_div_two.mpr h, add_div_two_lt_right.mpr h]
    have interior {x y : ℝ} (hx : 0 < x) (hy : y < 1) (h : x < y) :
        ∀ z ∈ [x,(x+y)/2,y], z ∈ Ioo (0:ℝ) 1 := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hx,h.trans hy⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hx.trans (left_lt_add_div_two.mpr h), (add_div_two_lt_right.mpr h).trans hy⟩
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨hx.trans h, hy⟩
    obtain ⟨I, matchLevels, _⟩ := exists_deformation_matching_heights
      (xs := [a,(a+b)/2,b]) (ys := [c,(c+e)/2,e]) le_rfl le_rfl
      rfl (ordered strict) (ordered lt) (interior ha hb strict) (interior hc he lt)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at matchLevels
    exact ⟨I,matchLevels.1,matchLevels.2.2,matchLevels.2.1⟩

/-- Retime a complete single-event slicing to prescribed interior endpoints.
A point event has equal target endpoints and a coupon has distinct endpoints. -/
theorem exists_retimed_single (d : D.SlicedProjection) {a : Event G}
    (single : d.slices.events = [a]) {lo hi : ℝ} (hlo : 0 < lo) (hhi : hi < 1)
    (order : lo ≤ hi) (point : a.lower D = a.upper D ↔ lo = hi) :
    ∃ (I : Deformation) (e : (I.projection G D).SlicedProjection),
      d.realization = e.realization ∧ d.readWord = e.readWord ∧
      e.slices.events = [I.events G a] ∧
      (I.events G a).lower (I.projection G D) = lo ∧
      (I.events G a).upper (I.projection G D) = hi := by
  have occurs := (d.complete a).mp (single ▸ List.mem_singleton_self a)
  have interior := a.heights_interior D occurs
  obtain ⟨I, bot, top, center⟩ := exists_deformation_of_endpoints interior.1.1 interior.2.2
    hlo hhi (a.lower_le_upper D) order point
  have centers : I.PreservesCouponCenters G D := by
    intro q
    have h := (d.complete (.coupon q)).mpr trivial
    rw [single, List.mem_singleton] at h
    subst a
    exact center.trans (congrArg₂ (fun x y : ℝ ↦ (x+y)/2) bot.symm top.symm)
  obtain ⟨e, events, word⟩ := I.exists_slicing G D centers d
  refine ⟨I,e,(I.ambientIsotopic_mapColoredSurface G I.collared).isotopyClass_eq,
    word.symm, ?_, (I.event_lower G D a).trans bot, (I.event_upper G D a).trans top⟩
  rw [events, single, List.map_cons, List.map_nil]

end Turaev94.RibbonGraphs.StandardProjection.SlicedProjection
