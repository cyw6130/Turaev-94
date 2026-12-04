/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# The two branches of a single extremum

Rolle's theorem makes height injective on either side of the unique critical
parameter. A local minimum forces the left branch to descend and the right
branch to ascend. At a maximum the two orders reverse.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.SlicedProjection

open Set CategoryTheory Filter
open scoped Topology ContDiff

private theorem branches_of_minimum {f : ℝ → ℝ} {a : ℝ} (ha : a ∈ Ioo 0 1)
    (cf : Continuous f) (hm : IsLocalMin f a)
    (critical : ∀ u ∈ Ioo (0 : ℝ) 1, deriv f u = 0 → u = a) :
    StrictAntiOn f (Icc 0 a) ∧ StrictMonoOn f (Icc a 1) := by
  have inj {l r : ℝ} (lo : 0 ≤ l) (hi : r ≤ 1) (ex : a ∉ Ioo l r) : InjOn f (Icc l r) := by
    have distinct {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (lt : x < y) (e : f x = f y) : False := by
      obtain ⟨w,hw,zero⟩ := exists_deriv_eq_zero lt cf.continuousOn e
      have win : w ∈ Ioo l r := ⟨hx.1.trans_lt hw.1,hw.2.trans_le hy.2⟩
      exact ex (critical w ⟨lo.trans_lt win.1,win.2.trans_le hi⟩ zero ▸ win)
    intro x hx y hy eq
    exact le_antisymm (not_lt.mp (fun lt ↦ distinct hy hx lt eq.symm)) (not_lt.mp (fun lt ↦ distinct hx hy lt eq))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (show {x | f a ≤ f x} ∈ 𝓝 a from hm)
  obtain ⟨l,hl,small⟩ := exists_between (max_lt ha.1 (sub_lt_self a hr))
  obtain ⟨u,large,hu⟩ := exists_between (lt_min ha.2 (lt_add_of_pos_right a hr))
  have left : f a ≤ f l := sub (Metric.mem_ball.mpr (by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr small)]; linarith only [(max_lt_iff.mp hl).2]))
  have right : f a ≤ f u := sub (Metric.mem_ball.mpr (by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr large)]; linarith only [(lt_min_iff.mp hu).2]))
  refine ⟨?_,?_⟩
  · rcases cf.continuousOn.strictMonoOn_of_injOn_Icc' ha.1.le
      (inj le_rfl ha.2.le (fun h ↦ h.2.false)) with bad | good
    · exact (left.not_gt (bad ⟨(max_lt_iff.mp hl).1.le,small.le⟩ (right_mem_Icc.mpr ha.1.le) small)).elim
    · exact good
  · rcases cf.continuousOn.strictMonoOn_of_injOn_Icc' ha.2.le
      (inj ha.1.le le_rfl (fun h ↦ h.1.false)) with good | bad
    · exact good
    · exact (right.not_gt (bad (left_mem_Icc.mpr ha.2.le) ⟨large.le,(lt_min_iff.mp hu).1.le⟩ large)).elim

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- An annulus contributes both a minimum and a maximum, including extrema at
the angular seam. Both events occur in every complete slicing. -/
theorem annulus_extrema_mem_events (d : D.SlicedProjection) (a : Fin G.surface.annuli) :
    ∃ p q : G.surface.CorePoint, p.1 = .inr a ∧ q.1 = .inr a ∧
      Event.minimum p ∈ d.slices.events ∧ Event.maximum q ∈ d.slices.events := by
  let f := G.surface.heightFunction (.inr a)
  let point (u : ℝ) := G.surface.corePointAt (.inr a) u trivial
  have val (u : ℝ) : f (point u).2.val = f u :=
    congrArg Prod.snd (G.surface.location_corePointAt (.inr a) u trivial)
  have cf : ContinuousOn f (Icc 0 1) := (G.surface.contDiff_projectedCore _).continuous.snd.continuousOn
  obtain ⟨lo,_,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) cf
  obtain ⟨hi,_,high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cf
  have bottom (u : ℝ) := low (G.surface.coreParam_mem_Icc (point u))
  have top (u : ℝ) := high (G.surface.coreParam_mem_Icc (point u))
  refine ⟨point lo,point hi,rfl,rfl,(d.complete _).mpr ⟨trivial,?_⟩,(d.complete _).mpr ⟨trivial,?_⟩⟩
  · exact Filter.Eventually.of_forall fun u ↦ (val lo).le.trans ((bottom u).trans_eq (val u))
  · exact Filter.Eventually.of_forall fun u ↦ (val u).symm.le.trans ((top u).trans_eq (val hi).symm)

/-- A complete strip with at most one event has no annuli, for arbitrary
input and output boundaries. -/
theorem annuli_eq_zero_of_length_le_one (d : D.SlicedProjection)
    (len : d.slices.events.length ≤ 1) : G.surface.annuli = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro ha
  obtain ⟨p,q,_,_,hm,hM⟩ := d.annulus_extrema_mem_events ⟨0,ha⟩
  generalize he : d.slices.events = es at hm hM len
  cases es with
  | nil => exact List.not_mem_nil hm
  | cons e es =>
    have hn : es = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst es
    cases (List.mem_singleton.mp hm).trans (List.mem_singleton.mp hM).symm

private theorem only_event (d : D.SlicedProjection) {e : Event G} (he : d.slices.events = [e])
    (q : Event G) : q.Occurs ↔ q = e := by rw [← d.complete,he,List.mem_singleton]

private theorem unique_critical_parameter (d : D.SlicedProjection) (r : G.surface.Strand)
    (a : {t // t ∈ G.surface.coreDomain r})
    (single : d.slices.events = [.minimum ⟨r,a⟩] ∨ d.slices.events = [.maximum ⟨r,a⟩]) :
    ∀ t ∈ G.surface.coreDomain r, deriv (G.surface.heightFunction r) t = 0 → t = a.val := by
  intro t ht eq
  let p : G.surface.CorePoint := ⟨r,t,ht⟩
  have zero : (G.surface.tangent p).2 = 0 := (G.surface.deriv_heightFunction p).symm.trans eq
  rcases single with h | h <;> rcases d.generic.critical_extremum p zero with hm | hm
  · exact congrArg (fun q : G.surface.CorePoint ↦ q.2.val) (Event.minimum.inj ((d.only_event h _).mp hm))
  · cases (d.only_event h _).mp hm
  · cases (d.only_event h _).mp hm
  · exact congrArg (fun q : G.surface.CorePoint ↦ q.2.val) (Event.maximum.inj ((d.only_event h _).mp hm))

private theorem end_height_of_no_coupon (hc : Fin G.surface.coupons → False)
    (b : Fin G.surface.bands) (e : Base) :
    G.surface.heightFunction (.inl b) e.coordinate = 0 ∨ G.surface.heightFunction (.inl b) e.coordinate = 1 := by
  have mem : (G.surface.band b).param (1/2,e.coordinate) ∈ (G.surface.band b).base e := ⟨1/2,by norm_num,rfl⟩
  rw [G.surface.base_eq] at mem
  cases h : G.surface.ends (b,e) with
  | input i => rw [h] at mem; exact .inl mem.2.2
  | output i => rw [h] at mem; exact .inr mem.2.2
  | coupon q _ _ => exact (hc q).elim

/-- In a strip whose only event is a band minimum, both ends of that band reach the
upper plane and height is strictly monotone on each of the two branches. -/
theorem band_height_of_single_minimum (d : D.SlicedProjection) (b : Fin G.surface.bands)
    (a : {t // t ∈ G.surface.coreDomain (.inl b)})
    (single : d.slices.events = [.minimum ⟨.inl b,a⟩]) :
    let f := G.surface.heightFunction (.inl b)
    f 0 = 1 ∧ f 1 = 1 ∧ StrictAntiOn f (Icc 0 a.val) ∧ StrictMonoOn f (Icc a.val 1) := by
  let p : G.surface.CorePoint := ⟨.inl b,a⟩
  have occurs : (Event.minimum p).Occurs := (d.only_event single _).mpr rfl
  have interior : a.val ∈ Ioo 0 1 := occurs.1
  have branches := branches_of_minimum interior (G.surface.contDiff_projectedCore (.inl b)).continuous.snd
    occurs.2 (fun u hu ↦ d.unique_critical_parameter (.inl b) a (.inl single) u (Ioo_subset_Icc_self hu))
  have hc (q : Fin G.surface.coupons) : False := by cases (d.only_event single (.coupon q)).mp trivial
  have zpos : 0 < G.surface.heightFunction (.inl b) a.val := (G.surface.core_height_interior occurs.1).1
  refine ⟨(end_height_of_no_coupon hc b .bottom).resolve_left (ne_of_gt (zpos.trans ?_)),
    (end_height_of_no_coupon hc b .top).resolve_left (ne_of_gt (zpos.trans ?_)),branches⟩
  · exact branches.1 (left_mem_Icc.mpr interior.1.le) (right_mem_Icc.mpr interior.1.le) interior.1
  · exact branches.2 (left_mem_Icc.mpr interior.2.le) (right_mem_Icc.mpr interior.2.le) interior.2

/-- In a strip whose only event is a band maximum, both ends of that band reach the
lower plane and the core first ascends and then descends. -/
theorem band_height_of_single_maximum (d : D.SlicedProjection) (b : Fin G.surface.bands)
    (a : {t // t ∈ G.surface.coreDomain (.inl b)})
    (single : d.slices.events = [.maximum ⟨.inl b,a⟩]) :
    let f := G.surface.heightFunction (.inl b)
    f 0 = 0 ∧ f 1 = 0 ∧ StrictMonoOn f (Icc 0 a.val) ∧ StrictAntiOn f (Icc a.val 1) := by
  let p : G.surface.CorePoint := ⟨.inl b,a⟩
  let f := G.surface.heightFunction (.inl b)
  have occurs : (Event.maximum p).Occurs := (d.only_event single _).mpr rfl
  have interior : a.val ∈ Ioo 0 1 := occurs.1
  have cf : Continuous f := (G.surface.contDiff_projectedCore (.inl b)).continuous.snd
  have branches := branches_of_minimum interior cf.neg occurs.2.neg (fun u hu eq ↦ by
    rw [deriv.neg] at eq
    exact d.unique_critical_parameter (.inl b) a (.inr single) u (Ioo_subset_Icc_self hu) (neg_eq_zero.mp eq))
  have inc : StrictMonoOn f (Icc 0 a.val) := fun _ hx _ hy lt ↦ neg_lt_neg_iff.mp (branches.1 hx hy lt)
  have dec : StrictAntiOn f (Icc a.val 1) := fun _ hx _ hy lt ↦ neg_lt_neg_iff.mp (branches.2 hx hy lt)
  have hc (q : Fin G.surface.coupons) : False := by cases (d.only_event single (.coupon q)).mp trivial
  have zlt : f a.val < 1 := (G.surface.core_height_interior occurs.1).2
  refine ⟨(end_height_of_no_coupon hc b .bottom).resolve_right (ne_of_lt (lt_trans ?_ zlt)),
    (end_height_of_no_coupon hc b .top).resolve_right (ne_of_lt (lt_trans ?_ zlt)),inc,dec⟩
  · exact inc (left_mem_Icc.mpr interior.1.le) (right_mem_Icc.mpr interior.1.le) interior.1
  · exact dec (left_mem_Icc.mpr interior.2.le) (right_mem_Icc.mpr interior.2.le) interior.2

private theorem two_parameters {f : ℝ → ℝ} {a z : ℝ} (ha : a ∈ Icc 0 1) (cf : Continuous f)
    (left : StrictAntiOn f (Icc 0 a)) (right : StrictMonoOn f (Icc a 1))
    (hz : f a < z) (lo : z ≤ f 0) (hi : z ≤ f 1) :
    ∃ l ∈ Ico 0 a, ∃ r ∈ Ioc a 1, ∀ u ∈ Icc 0 1, f u = z ↔ u = l ∨ u = r := by
  obtain ⟨l,hl,lh⟩ := intermediate_value_Icc' ha.1 cf.continuousOn ⟨hz.le,lo⟩
  obtain ⟨r,hr,rh⟩ := intermediate_value_Icc ha.2 cf.continuousOn ⟨hz.le,hi⟩
  have ne {u : ℝ} (eq : f u = z) : u ≠ a := fun h ↦ hz.ne (h ▸ eq)
  refine ⟨l,⟨hl.1,hl.2.lt_of_ne (ne lh)⟩,r,⟨hr.1.lt_of_ne (ne rh).symm,hr.2⟩,fun u hu ↦ ⟨?_,?_⟩⟩
  · intro eq
    rcases le_total u a with lt | gt
    · exact .inl (left.injOn ⟨hu.1,lt⟩ hl (eq.trans lh.symm))
    · exact .inr (right.injOn ⟨gt,hu.2⟩ hr (eq.trans rh.symm))
  · rintro (rfl | rfl)
    · exact lh
    · exact rh

/-- Each level above the unique minimum and at or below height one meets the bend core
at exactly two parameters, one on each side of the minimum. -/
theorem band_fiber_of_single_minimum (d : D.SlicedProjection) (b : Fin G.surface.bands)
    (a : {t // t ∈ G.surface.coreDomain (.inl b)})
    (single : d.slices.events = [.minimum ⟨.inl b,a⟩]) {z : ℝ}
    (hz : z ∈ Ioc (G.surface.heightFunction (.inl b) a.val) 1) :
    ∃ l ∈ Ico 0 a.val, ∃ r ∈ Ioc a.val 1, ∀ u ∈ Icc 0 1,
      G.surface.heightFunction (.inl b) u = z ↔ u = l ∨ u = r := by
  obtain ⟨lo,hi,dec,inc⟩ := d.band_height_of_single_minimum b a single
  exact two_parameters a.property (G.surface.contDiff_projectedCore (.inl b)).continuous.snd
    dec inc hz.1 (lo.symm ▸ hz.2) (hi.symm ▸ hz.2)

/-- Each level at or above height zero and below the unique maximum meets the bend core
at exactly two parameters, one on each side of the maximum. -/
theorem band_fiber_of_single_maximum (d : D.SlicedProjection) (b : Fin G.surface.bands)
    (a : {t // t ∈ G.surface.coreDomain (.inl b)})
    (single : d.slices.events = [.maximum ⟨.inl b,a⟩]) {z : ℝ}
    (hz : z ∈ Ico 0 (G.surface.heightFunction (.inl b) a.val)) :
    ∃ l ∈ Ico 0 a.val, ∃ r ∈ Ioc a.val 1, ∀ u ∈ Icc 0 1,
      G.surface.heightFunction (.inl b) u = z ↔ u = l ∨ u = r := by
  obtain ⟨lo,hi,inc,dec⟩ := d.band_height_of_single_maximum b a single
  let f := G.surface.heightFunction (.inl b)
  change f 0 = 0 at lo
  change f 1 = 0 at hi
  have cf : Continuous f := (G.surface.contDiff_projectedCore (.inl b)).continuous.snd
  obtain ⟨l,hl,r,hr,fiber⟩ := two_parameters (f := -f) a.property cf.neg
    (fun _ hx _ hy lt ↦ neg_lt_neg (inc hx hy lt)) (fun _ hx _ hy lt ↦ neg_lt_neg (dec hx hy lt))
    (neg_lt_neg hz.2) (neg_le_neg (lo.trans_le hz.1)) (neg_le_neg (hi.trans_le hz.1))
  exact ⟨l,hl,r,hr,fun u hu ↦ neg_inj.symm.trans (fiber u hu)⟩

end Turaev94.RibbonGraphs.StandardProjection.SlicedProjection
