/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CrossingCuts
import Turaev94.RibbonGraphs.ProjectionProofs.GenericExistence
import Turaev94.RibbonGraphs.ProjectionProofs.BoundaryCuts

/-!
# Gluing one-sided cuts through the gaps between events

The exterior gaps are treated by the one-sided cuts in the boundary collars.
For an interior gap, cuts sampled from its two ends read the same colors by
regular evolution. This gives a complete slicing for a generic projection whose
events are all crossings.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Filter Set
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

theorem Event.bounds_in_open_slab (e : Event G) (he : e.Occurs) :
    0 < e.lower D ∧ e.upper D < 1 := by
  cases e with
  | minimum p | maximum p => exact G.surface.core_height_interior he.1
  | crossing p q => exact G.surface.core_height_interior (D.interior_crossings p q he).1
  | coupon q =>
    let F := D.frame q
    have interior (z : ℝ) (hz : z ∈ Icc F.bottom F.top) : z ∈ Ioo 0 1 := by
      apply G.surface.coupon_interior q (p := (F.left,F.depth,z))
      rw [(D.flat q).1]
      exact ⟨⟨⟨le_rfl,F.width_pos.le⟩,hz⟩,rfl⟩
    exact ⟨(interior _ ⟨le_rfl,F.height_pos.le⟩).1,(interior _ ⟨F.height_pos.le,le_rfl⟩).2⟩

private theorem colors_eq_across_gap (hg : D.IsGeneric) {a b : ℝ} (lo : 0 ≤ a)
    (lt : a < b) (hi : b ≤ 1) {u v : List (SignedColor C)}
    (ha : ∀ᶠ z in 𝓝[>] a, ∃ M : CutContext G z univ, M.colors = u)
    (hb : ∀ᶠ z in 𝓝[<] b, ∃ M : CutContext G z univ, M.colors = v)
    (free : ∀ e : Event G, e.Occurs → e.upper D ≤ a ∨ b ≤ e.lower D) : u = v := by
  obtain ⟨c,hac,hcb⟩ := exists_between lt
  have hx' : ∀ᶠ w in 𝓝[>] a, w ∈ Ioo a c := Ioo_mem_nhdsGT hac
  have hy' : ∀ᶠ w in 𝓝[<] b, w ∈ Ioo c b := Ioo_mem_nhdsLT hcb
  obtain ⟨x,hx,L,hl⟩ := (hx'.and ha).exists
  obtain ⟨y,hy,M,hm⟩ := (hy'.and hb).exists
  apply hl.symm.trans (Eq.trans _ hm)
  apply hg.colors_eq_of_no_event (hx.2.trans hy.1).le (lo.trans_lt hx.1) (hy.2.trans_le hi) _ L M
  intro z hz e he hit
  rcases free e he with low | high
  · exact (low.trans_lt hx.1).not_ge (hz.1.trans hit.2)
  · exact (hy.2.trans_le high).not_ge (hit.1.trans hz.2)

/-- Existence of matching one-sided cuts at each singular event suffices to slice
a generic standard projection, including the case where its event set is empty. -/
theorem IsGeneric.nonempty_slicedProjection_of_one_sided_cuts (hg : D.IsGeneric)
    (cuts : ∀ (S : HorizontalSlice D) (side : Base),
      ∀ᶠ w in 𝓝[side.select (Iio (S.feature.event.lower D)) (Ioi (S.feature.event.upper D))]
        (side.select (S.feature.event.lower D) (S.feature.event.upper D)),
        ∃ M : CutContext G w univ, M.colors = side.select S.bottom S.top) :
    Nonempty D.SlicedProjection := by
  obtain ⟨L,complete,ordered⟩ := hg.exists_ordered_horizontalSlices
  apply nonempty_slicedProjection_of_matching_cuts hg L complete ordered
  have matchCuts (K : List (HorizontalSlice D))
      (order : K.Pairwise fun S T ↦ S.feature.event.upper D < T.feature.event.lower D)
      (a : ℝ) (u : List (SignedColor C)) (ha : 0 ≤ a) (ha' : a < 1)
      (before : ∀ S ∈ K, a < S.feature.event.lower D)
      (cover : ∀ e : Event G, e.Occurs → e.upper D ≤ a ∨ ∃ S ∈ K, S.feature.event = e)
      (previous : ∀ᶠ w in 𝓝[>] a, ∃ M : CutContext G w univ, M.colors = u) :
      u :: K.map HorizontalSlice.top = K.map HorizontalSlice.bottom ++ [t] := by
    induction K generalizing a u with
    | nil =>
      have top : ∀ᶠ w in 𝓝[<] (1 : ℝ), ∃ M : CutContext G w univ, M.colors = t := by
        have bound := eventually_nhdsWithin_iff.mp (eventually_exists_cutContext_boundary G .top)
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)),bound.filter_mono nhdsWithin_le_nhds]
          with w hw hb
        exact hb ⟨hw.1.le,hw.2.le⟩
      have eq := colors_eq_across_gap hg ha ha' le_rfl previous top (fun e he ↦
        (cover e he).imp_right (by rintro ⟨S,hS,_⟩; exact (List.not_mem_nil hS).elim))
      exact congrArg (fun v ↦ [v]) eq
    | cons S K ih =>
      have first := before S List.mem_cons_self
      have later := (List.pairwise_cons.mp order).1
      have mate := colors_eq_across_gap hg ha first
        (S.feature.event.lower_le_upper D |>.trans (S.feature.event.bounds_in_open_slab S.feature.occurs).2.le)
        previous (cuts S .bottom) (fun e he ↦ (cover e he).imp_right (by
          rintro ⟨T,hT,rfl⟩
          obtain rfl | hT := List.mem_cons.mp hT
          · exact le_rfl
          · exact (S.feature.event.lower_le_upper D).trans (later _ hT).le))
      have a_le := first.le.trans (S.feature.event.lower_le_upper D)
      have tail := ih (List.pairwise_cons.mp order).2 _ S.top (ha.trans a_le)
        (S.feature.event.bounds_in_open_slab S.feature.occurs).2 later (by
          intro e he
          rcases cover e he with low | ⟨T,hT,rfl⟩
          · exact Or.inl (low.trans a_le)
          · obtain rfl | hT := List.mem_cons.mp hT
            · exact Or.inl le_rfl
            · exact Or.inr ⟨T,hT,rfl⟩) (cuts S .top)
      exact congrArg₂ List.cons mate tail
  apply matchCuts L ordered 0 s le_rfl zero_lt_one
    (fun S _ ↦ (S.feature.event.bounds_in_open_slab S.feature.occurs).1)
    (fun e he ↦ Or.inr (List.mem_map.mp ((complete e).mpr he)))
  have bound := eventually_nhdsWithin_iff.mp (eventually_exists_cutContext_boundary G .bottom)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)),bound.filter_mono nhdsWithin_le_nhds]
    with w hw hb
  exact hb ⟨hw.1.le,hw.2.le⟩

/-- A generic projection whose only events are transverse crossings admits a complete slicing. -/
theorem IsGeneric.nonempty_slicedProjection_of_crossings (hg : D.IsGeneric)
    (events : ∀ e : Event G, e.Occurs → ∃ p q, e = .crossing p q) : Nonempty D.SlicedProjection := by
  apply hg.nonempty_slicedProjection_of_one_sided_cuts
  intro S side
  obtain ⟨p,q,he⟩ := events S.feature.event S.feature.occurs
  have cuts := hg.eventually_exists_cutContext_crossing S he side
  cases side <;> simpa only [Base.select,he,Event.lower,Event.upper] using cuts

end Turaev94.RibbonGraphs.StandardProjection
