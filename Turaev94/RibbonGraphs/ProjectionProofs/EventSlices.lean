/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Mathlib.Data.Finset.Sort

/-!
# Reading individual singular levels

For a generic standard projection, each event determines one horizontal slice. At the
center of the event, every branch strictly to its left or right is regular and has its
own abscissa. A crossing also has regular height on both of its branches.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

theorem Event.lower_le_upper (D : StandardProjection G) (e : Event G) : e.lower D ≤ e.upper D := by
  cases e with
  | coupon q => exact (D.frame q).height_pos.le
  | _ => exact le_rfl

theorem Event.center_mem (D : StandardProjection G) (e : Event G) :
    (e.lower D + e.upper D) / 2 ∈ Icc (e.lower D) (e.upper D) :=
  ⟨by linarith only [e.lower_le_upper D], by linarith only [e.lower_le_upper D]⟩

/-- A horizontal line can meet the height interval of at most one occurring event. -/
theorem IsGeneric.eq_of_height_mem (h : D.IsGeneric) {e f : Event G} (he : e.Occurs)
    (hf : f.Occurs) {z : ℝ} (hz : z ∈ Icc (e.lower D) (e.upper D))
    (hw : z ∈ Icc (f.lower D) (f.upper D)) : e = f := by
  by_contra hne
  obtain hlt | hlt := h.isolated e f he hf hne
  · exact (hz.2.trans_lt hlt).not_ge hw.1
  · exact (hw.2.trans_lt hlt).not_ge hz.1

private theorem IsGeneric.extremum_at (h : D.IsGeneric) (p : G.surface.CorePoint)
    (hp : (G.surface.tangent p).2 = 0) :
    ∃ f : Event G, f.Occurs ∧ (f = .minimum p ∨ f = .maximum p) ∧
      (G.surface.location p).2 ∈ Icc (f.lower D) (f.upper D) := by
  rcases h.critical_extremum p hp with hm | hm
  · exact ⟨.minimum p, hm, Or.inl rfl, le_rfl, le_rfl⟩
  · exact ⟨.maximum p, hm, Or.inr rfl, le_rfl, le_rfl⟩

/-- Both slopes used to read a crossing have nonzero height component. -/
theorem IsGeneric.crossing_regular (h : D.IsGeneric) {p q : G.surface.CorePoint}
    (hc : G.surface.Overcrossing p q) :
    (G.surface.tangent p).2 ≠ 0 ∧ (G.surface.tangent q).2 ≠ 0 := by
  suffices ∀ r : G.surface.CorePoint, G.surface.location r = G.surface.location p →
      (G.surface.tangent r).2 ≠ 0 from ⟨this p rfl, this q hc.1.symm⟩
  intro r hr hg
  obtain ⟨f, hf, hm, hz⟩ := h.extremum_at r hg
  have he := h.eq_of_height_mem (e := .crossing p q) hc hf
    (show (G.surface.location r).2 ∈ Icc _ _ by rw [hr]; exact ⟨le_rfl, le_rfl⟩) hz
  rcases hm with rfl | rfl <;> cases he

/-- Each occurring event supplies the local data for its generator. -/
theorem IsGeneric.exists_localFeature (h : D.IsGeneric) (e : Event G) (he : e.Occurs) :
    ∃ F : LocalFeature G, F.event = e := by
  cases e with
  | crossing p q =>
    obtain ⟨hp, hq⟩ := h.crossing_regular he
    exact ⟨.crossing p q he hp hq, rfl⟩
  | minimum p => exact ⟨.minimum p he, rfl⟩
  | maximum p => exact ⟨.maximum p he, rfl⟩
  | coupon q => exact ⟨.coupon q, rfl⟩

/-- The branches outside the horizontal extent of the event form an ordered cut. -/
theorem IsGeneric.nonempty_cutContext_of_disjoint (h : D.IsGeneric) {e : Event G} (he : e.Occurs)
    {z : ℝ} (hz : z ∈ Icc (e.lower D) (e.upper D)) {R : Set ℝ}
    (hR : Disjoint R (Icc (e.left D) (e.right D))) : Nonempty (CutContext G z R) := by
  apply h.nonempty_cutContext
  · intro p hp hx hv
    obtain ⟨f, hf, hm, hmem⟩ := h.extremum_at p hv
    have eq := h.eq_of_height_mem hf he hmem (hp ▸ hz)
    subst e
    cases hm with
    | inl hm => subst f; exact disjoint_left.mp hR hx ⟨le_rfl, le_rfl⟩
    | inr hm => subst f; exact disjoint_left.mp hR hx ⟨le_rfl, le_rfl⟩
  · intro p hp q hq hpx
    have heq : G.surface.location p = G.surface.location q := Prod.ext hpx (hp.1.trans hq.1.symm)
    by_contra hne
    have impossible {a b : G.surface.CorePoint} (hc : G.surface.Overcrossing a b)
        (ha : (G.surface.location a).2 = z) (hx : (G.surface.location a).1 ∈ R) : False := by
      have eq := h.eq_of_height_mem (e := .crossing a b) hc he
        (show z ∈ Icc _ _ from ⟨ha.le, ha.ge⟩) hz
      subst e
      exact disjoint_left.mp hR hx ⟨le_rfl, le_rfl⟩
    rcases lt_or_gt_of_ne (D.separated_depth p q hne heq) with hl | hl
    · exact impossible ⟨heq, hl⟩ hp.1 hp.2
    · exact impossible ⟨heq.symm, hl⟩ hq.1 hq.2

/-- Every singular event of a generic standard projection can be read with both contexts. -/
theorem IsGeneric.exists_horizontalSlice (h : D.IsGeneric) (e : Event G) (he : e.Occurs) :
    ∃ S : HorizontalSlice D, S.feature.event = e := by
  obtain ⟨F, rfl⟩ := h.exists_localFeature e he
  have center := F.event.center_mem D
  obtain ⟨l⟩ := h.nonempty_cutContext_of_disjoint he center
    (R := Iio (F.event.left D)) (disjoint_left.mpr fun _ hl hm ↦ hl.not_ge hm.1)
  obtain ⟨r⟩ := h.nonempty_cutContext_of_disjoint he center
    (R := Ioi (F.event.right D)) (disjoint_left.mpr fun _ hr hm ↦ hr.not_ge hm.2)
  exact ⟨⟨F, l, r⟩, rfl⟩

/-- Read all geometric events, in order, including the full height intervals of coupons. -/
theorem IsGeneric.exists_ordered_horizontalSlices (h : D.IsGeneric) :
    ∃ L : List (HorizontalSlice D),
      (∀ e : Event G, e ∈ L.map (fun S ↦ S.feature.event) ↔ e.Occurs) ∧
      L.Pairwise (fun S T ↦ S.feature.event.upper D < T.feature.event.lower D) := by
  classical
  let A := {e : Event G // e.Occurs}
  let : Fintype A := h.finite.fintype
  have inj : Function.Injective (fun e : A ↦ e.val.lower D) := by
    intro a b hab
    apply Subtype.ext (h.eq_of_height_mem a.property b.property
      ⟨le_rfl, a.val.lower_le_upper D⟩ _)
    exact ⟨hab.ge, hab.le.trans (b.val.lower_le_upper D)⟩
  let : LinearOrder A := LinearOrder.lift' (fun e : A ↦ e.val.lower D) inj
  choose slice hslice using fun a : A ↦ h.exists_horizontalSlice a.val a.property
  let events := (Finset.univ : Finset A).sort
  refine ⟨events.map slice, ?_, List.pairwise_map.mpr ?_⟩
  · intro e
    rw [List.map_map]
    constructor
    · intro he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
      simpa only [Function.comp_apply, hslice] using a.property
    · intro he
      let a : A := ⟨e, he⟩
      exact List.mem_map.mpr ⟨a, (Finset.mem_sort _).mpr (Finset.mem_univ _), hslice a⟩
  · apply Finset.univ.sortedLT_sort.pairwise.imp
    intro a b hab
    change a.val.lower D < b.val.lower D at hab
    rw [hslice, hslice]
    rcases h.isolated a.val b.val a.property b.property (ne_of_apply_ne _ hab.ne) with hl | hl
    · exact hl
    · exact ((b.val.lower_le_upper D).trans_lt hl).not_ge hab.le |>.elim

end Turaev94.RibbonGraphs.StandardProjection
