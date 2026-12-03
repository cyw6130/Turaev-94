/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedBendProjection
public import Turaev94.RibbonGraphs.RealizationProofs.SingleSlice

/-!
# The unique singular slice of a quadratic bend

The minimum or maximum is the only event, and the horizontal line through it meets the
core only at the extremum. This supplies both empty contexts of the elementary slice.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.SlicedBend

open RibbonGraphs CategoryTheory Set StandardProjection

open _root_.Turaev94.RibbonGraphs.QuadraticBend (coreHeight isLocalMin_coreHeight_iff isLocalMax_coreHeight_iff coreHeight_second_deriv coreHeight_sub_half)

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
variable {f z : ℝ} (chart : ∀ (i : Fin G.surface.bands) (v : ℝ),
  G.surface.projectedCore (.inl i) v = (3/2 + f*(1/2)*(2*v-1), coreHeight f z v))

def center (i : Fin G.surface.bands) : G.surface.CorePoint :=
  ⟨.inl i, 1/2, by change (1/2 : ℝ) ∈ Icc 0 1; norm_num⟩

include chart in
theorem min_iff (hf : f ≠ 0) (i : Fin G.surface.bands) (v : {x : ℝ // x ∈ Icc 0 1}) :
    (Event.minimum (G := G) ⟨.inl i, v⟩).Occurs ↔ 0 < f ∧ v.val = 1/2 := by
  change _ ∧ IsLocalMin (G.surface.heightFunction (.inl i)) v.val ↔ _
  rw [heightFunction_eq chart, isLocalMin_coreHeight_iff hf]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  change v.val ∈ Ioo 0 1
  rw [h.2]
  norm_num

include chart in
theorem max_iff (hf : f ≠ 0) (i : Fin G.surface.bands) (v : {x : ℝ // x ∈ Icc 0 1}) :
    (Event.maximum (G := G) ⟨.inl i, v⟩).Occurs ↔ f < 0 ∧ v.val = 1/2 := by
  change _ ∧ IsLocalMax (G.surface.heightFunction (.inl i)) v.val ↔ _
  rw [heightFunction_eq chart, isLocalMax_coreHeight_iff hf]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  change v.val ∈ Ioo 0 1
  rw [h.2]
  norm_num

/-- The feature at the unique interior extremal parameter. -/
def feature (hf : f ≠ 0) (i : Fin G.surface.bands) : LocalFeature G :=
  if h : 0 < f then .minimum (center i) ((min_iff chart hf i _).2 ⟨h,rfl⟩)
  else .maximum (center i) ((max_iff chart hf i _).2 ⟨lt_of_le_of_ne (le_of_not_gt h) hf,rfl⟩)

private theorem center_eq {i j : Fin G.surface.bands} (hb : G.surface.bands = 1)
    {v : {x : ℝ // x ∈ Icc 0 1}} (h : v.val = 1/2) :
    (⟨.inl j, v⟩ : G.surface.CorePoint) = center i := by
  have hi : j = i := (finCongr hb).injective (Subsingleton.elim (α := Fin 1) _ _)
  subst j
  cases Subtype.ext (a2 := (⟨1/2, by norm_num⟩ : {x : ℝ // x ∈ Icc 0 1})) h
  rfl

theorem event_eq_extremum (hf : f ≠ 0) (i : Fin G.surface.bands)
    (hb : G.surface.bands = 1) (ha : G.surface.annuli = 0) (hc : G.surface.coupons = 0)
    (e : Event G) (he : e.Occurs) : e = (feature chart hf i).event := by
  cases e with
  | crossing p q =>
    exact (lt_irrefl _ ((location_injective chart hf hb ha he.1) ▸ he.2)).elim
  | minimum p =>
    obtain ⟨j | a, v⟩ := p
    · obtain ⟨hpos, hv⟩ := (min_iff chart hf j v).mp he
      rw [feature, dite_eq_left hpos]
      exact congrArg Event.minimum (center_eq hb hv)
    · exact Fin.elim0 (a.cast ha)
  | maximum p =>
    obtain ⟨j | a, v⟩ := p
    · obtain ⟨hneg, hv⟩ := (max_iff chart hf j v).mp he
      rw [feature, dite_eq_right hneg.not_gt]
      exact congrArg Event.maximum (center_eq hb hv)
    · exact Fin.elim0 (a.cast ha)
  | coupon q => exact Fin.elim0 (q.cast hc)

theorem projection_isGeneric (hf : f ≠ 0) (i : Fin G.surface.bands) (hb : G.surface.bands = 1)
    (ha : G.surface.annuli = 0) (hc : G.surface.coupons = 0)
    (bb : ∀ j, (G.surface.band j).IsBlackboard) :
    (projection chart hf hb ha hc bb).IsGeneric where
  finite := (Set.finite_singleton _).subset fun e he ↦ event_eq_extremum chart hf i hb ha hc e he
  isolated e e' h h' ne := (ne ((event_eq_extremum chart hf i hb ha hc e h).trans
    (event_eq_extremum chart hf i hb ha hc e' h').symm)).elim
  critical_extremum p h := by
    obtain ⟨j | a, v⟩ := p
    · rw [tangent_eq chart j v] at h
      have hv := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hf)
      rcases hf.lt_or_gt with hn | hp
      · exact Or.inr ((max_iff chart hf j v).mpr ⟨hn,hv⟩)
      · exact Or.inl ((min_iff chart hf j v).mpr ⟨hp,hv⟩)
    · exact Fin.elim0 (a.cast ha)
  min_nondegenerate p h := by
    obtain ⟨j | a, v⟩ := p
    · change 0 < deriv (deriv (G.surface.heightFunction (.inl j))) v.val
      rw [heightFunction_eq chart, coreHeight_second_deriv]
      exact ((min_iff chart hf j v).mp h).1
    · exact Fin.elim0 (a.cast ha)
  max_nondegenerate p h := by
    obtain ⟨j | a, v⟩ := p
    · change deriv (deriv (G.surface.heightFunction (.inl j))) v.val < 0
      rw [heightFunction_eq chart, coreHeight_second_deriv]
      exact ((max_iff chart hf j v).mp h).1
    · exact Fin.elim0 (a.cast ha)

include chart in
theorem location_eq_center_of_height_eq (hf : f ≠ 0) (i : Fin G.surface.bands)
    (ha : G.surface.annuli = 0) (p : G.surface.CorePoint)
    (he : (G.surface.location p).2 = (G.surface.location (center i)).2) :
    G.surface.location p = G.surface.location (center i) := by
  obtain ⟨j | a, v⟩ := p
  · change (G.surface.projectedCore (.inl j) v.val).2 =
      (G.surface.projectedCore (.inl i) (1/2)).2 at he
    rw [chart j, chart i] at he
    have h := coreHeight_sub_half f z v.val
    change coreHeight f z v.val = coreHeight f z (1/2) at he
    rw [he, sub_self] at h
    have ht := pow_eq_zero_iff (n := 2) (by decide) |>.mp
      ((mul_eq_zero.mp h.symm).resolve_left (div_ne_zero hf (by norm_num)))
    change G.surface.projectedCore (.inl j) v.val = G.surface.projectedCore (.inl i) (1/2)
    rw [sub_eq_zero.mp ht, chart j, chart i]
  · exact Fin.elim0 (a.cast ha)

theorem feature_context (hf : f ≠ 0) (i : Fin G.surface.bands) (ha : G.surface.annuli = 0)
    {D : StandardProjection G} (p : G.surface.CorePoint)
    (hz : (G.surface.location p).2 =
      (((feature chart hf i).event.lower D) + ((feature chart hf i).event.upper D))/2) :
    (G.surface.location p).1 ∈ Icc ((feature chart hf i).event.left D)
      ((feature chart hf i).event.right D) := by
  by_cases h : 0 < f <;>
    simp only [feature, h, ↓reduceDIte, LocalFeature.event, Event.lower, Event.upper,
      Event.left, Event.right] at hz ⊢
  all_goals
    rw [location_eq_center_of_height_eq chart hf i ha p (by linarith)]
    exact ⟨le_rfl,le_rfl⟩

end

end Turaev94.RibbonGraphs.SlicedBend
