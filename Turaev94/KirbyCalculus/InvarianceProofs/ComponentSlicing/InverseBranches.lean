/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.CutFibers
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.Finset.Sort

/-!
# Local inverse branches at geometric events

Local inverses of the height coordinate track regular strands and the attached bands at a coupon.

The private lemmas are taken from the generic slicing proof at commit
`1b209bc`, restricted to the dependencies of the component-marked slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory Set
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem Event.lower_le_upper (D : StandardProjection G) (e : Event G) : e.lower D ≤ e.upper D := by
  cases e with
  | coupon q => exact (D.frame q).height_pos.le
  | _ => exact le_rfl

private theorem Event.center_mem (D : StandardProjection G) (e : Event G) :
    (e.lower D + e.upper D) / 2 ∈ Icc (e.lower D) (e.upper D) :=
  ⟨by linarith only [e.lower_le_upper D], by linarith only [e.lower_le_upper D]⟩

/-- A horizontal line can meet the height interval of at most one occurring event. -/
private theorem IsGeneric.eq_of_height_mem (h : D.IsGeneric) {e f : Event G} (he : e.Occurs)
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
private theorem IsGeneric.crossing_regular (h : D.IsGeneric) {p q : G.surface.CorePoint}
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
private theorem IsGeneric.exists_localFeature (h : D.IsGeneric) (e : Event G) (he : e.Occurs) :
    ∃ F : LocalFeature G, F.event = e := by
  cases e with
  | crossing p q =>
    obtain ⟨hp, hq⟩ := h.crossing_regular he
    exact ⟨.crossing p q he hp hq, rfl⟩
  | minimum p => exact ⟨.minimum p he, rfl⟩
  | maximum p => exact ⟨.maximum p he, rfl⟩
  | coupon q => exact ⟨.coupon q, rfl⟩

/-- The branches outside the horizontal extent of the event form an ordered cut. -/
private theorem IsGeneric.nonempty_cutContext_of_disjoint (h : D.IsGeneric) {e : Event G} (he : e.Occurs)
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
private theorem IsGeneric.exists_horizontalSlice (h : D.IsGeneric) (e : Event G) (he : e.Occurs) :
    ∃ S : HorizontalSlice D, S.feature.event = e := by
  obtain ⟨F, rfl⟩ := h.exists_localFeature e he
  have center := F.event.center_mem D
  obtain ⟨l⟩ := h.nonempty_cutContext_of_disjoint he center
    (R := Iio (F.event.left D)) (disjoint_left.mpr fun _ hl hm ↦ hl.not_ge hm.1)
  obtain ⟨r⟩ := h.nonempty_cutContext_of_disjoint he center
    (R := Ioi (F.event.right D)) (disjoint_left.mpr fun _ hr hm ↦ hr.not_ge hm.2)
  exact ⟨⟨F, l, r⟩, rfl⟩

/-- Read all geometric events, in order, including the full height intervals of coupons. -/
private theorem IsGeneric.exists_ordered_horizontalSlices (h : D.IsGeneric) :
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

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory Set Filter
open scoped Topology
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem couponCorePoint_exterior (q : Fin G.surface.coupons) (side : Base)
    (i : Fin (G.surface.arity q side)) :
    let a := G.surface.ends.symm (.coupon q side i)
    let h := G.surface.heightFunction (.inl a.1)
    let F := D.frame q
    ∀ᶠ u in 𝓝 a.2.coordinate, u ∈ Ioo (0 : ℝ) 1 → side.select (h u < F.bottom) (F.top < h u) := by
  let P := G.surface
  let a := P.ends.symm (.coupon q side i)
  let r : P.Strand := .inl a.1
  let F := D.frame q
  let f := P.projectedCore r
  have loc := D.couponCorePoint_location q side i
  have x0 : (f a.2.coordinate).1 ∈ Ioo F.left F.right := loc.1
  have y0 : (f a.2.coordinate).2 = F.baseHeight side := loc.2
  have sm := (P.contDiff_projectedCore r).continuous
  have near := sm.fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds x0)
  have off (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : f u ∉ F.rectangle := by
    intro hit
    let p : P.CorePoint := ⟨.inl a.1,u,Ioo_subset_Icc_self hu⟩
    obtain ⟨e,_,_,eq,_⟩ := (D.coupon_contacts p q).mp hit
    cases e
    · exact hu.1.ne' eq
    · exact hu.2.ne eq
  cases side
  · have ht : (f a.2.coordinate).2 < F.top := y0.trans_lt F.height_pos
    filter_upwards [near,sm.snd.continuousAt.eventually_lt continuousAt_const ht] with u hx hy hu
    exact lt_of_not_ge fun le ↦ off u hu ⟨Ioo_subset_Icc_self hx,le,hy.le⟩
  · have hb : F.bottom < (f a.2.coordinate).2 := F.height_pos.trans_eq y0.symm
    filter_upwards [near,continuousAt_const.eventually_lt sm.snd.continuousAt hb] with u hx hy hu
    exact lt_of_not_ge fun le ↦ off u hu ⟨Ioo_subset_Icc_self hx,hy.le,le⟩

private theorem deriv_pos_iff_of_exterior {h : ℝ → ℝ} {z d : ℝ} (e side : Base)
    (hd : HasDerivAt h d e.coordinate) (ne : d ≠ 0) (hz : h e.coordinate = z)
    (outside : ∀ᶠ u in 𝓝 e.coordinate, u ∈ Ioo (0 : ℝ) 1 → side.select (h u < z) (z < h u)) :
    0 < d ↔ e ≠ side := by
  have lim := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  cases e <;> cases side
  · apply iff_of_false _ (by simp)
    apply not_lt_of_ge (le_of_tendsto lim.2 ?_)
    filter_upwards [outside.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT zero_lt_one] with u hu hi
    exact (slope_nonpos_iff_of_le hi.1.le).mpr ((show h u < z from hu hi).le.trans_eq hz.symm)
  · apply iff_of_true _ (by decide)
    apply lt_of_le_of_ne (ge_of_tendsto lim.2 ?_) ne.symm
    filter_upwards [outside.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT zero_lt_one] with u hu hi
    exact (slope_nonneg_iff_of_le hi.1.le).mpr (hz.trans_le (show z < h u from hu hi).le)
  · apply iff_of_true _ (by decide)
    apply lt_of_le_of_ne (ge_of_tendsto lim.1 ?_) ne.symm
    filter_upwards [outside.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT zero_lt_one] with u hu hi
    rw [slope_comm]
    exact (slope_nonneg_iff_of_le hi.2.le).mpr ((show h u < z from hu hi).le.trans_eq hz.symm)
  · apply iff_of_false _ (by simp)
    apply not_lt_of_ge (le_of_tendsto lim.1 ?_)
    filter_upwards [outside.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT zero_lt_one] with u hu hi
    rw [slope_comm]
    exact (slope_nonpos_iff_of_le hi.2.le).mpr (hz.trans_le (show z < h u from hu hi).le)

/-- Height velocity and its incidence sign at the attached core point. -/
private theorem IsGeneric.couponCorePoint_tangent (hg : D.IsGeneric) (q : Fin G.surface.coupons)
    (e : Base) (i : Fin (G.surface.arity q e)) :
    let a := G.surface.ends.symm (.coupon q e i)
    let p := G.surface.couponCorePoint q e i
    (G.surface.tangent p).2 ≠ 0 ∧ (0 < (G.surface.tangent p).2 ↔ a.2 ≠ e) := by
  let P := G.surface
  let a := P.ends.symm (.coupon q e i)
  let p := P.couponCorePoint q e i
  have notInter : ¬ P.InteriorParameter p := by
    change a.2.coordinate ∉ Ioo (0 : ℝ) 1
    cases a.2 <;> simp [Base.coordinate]
  have reg : (P.tangent p).2 ≠ 0 := fun eq ↦ (hg.critical_extremum p eq).elim
    (fun h ↦ notInter h.1) (fun h ↦ notInter h.1)
  refine ⟨reg,?_⟩
  have dh : HasDerivAt (P.heightFunction p.1) (P.tangent p).2 p.2.val :=
    (P.deriv_heightFunction p) ▸ ((P.contDiff_projectedCore p.1).snd.differentiable (by decide) _).hasDerivAt
  apply deriv_pos_iff_of_exterior a.2 e dh reg (D.couponCorePoint_location q e i).2
  cases e <;> exact couponCorePoint_exterior (D := D) q _ i

/-- The sign of the branch agrees with the port convention on both coupon bases. -/
private theorem IsGeneric.regularColor_couponCorePoint (hg : D.IsGeneric) (q : Fin G.surface.coupons)
    (e : Base) (i : Fin (G.surface.arity q e)) :
    regularColor G (G.surface.couponCorePoint q e i) (hg.couponCorePoint_tangent q e i).1 =
      G.surface.signedColor G.bandColor (.coupon q e i) := by
  have ⟨reg,hs⟩ := hg.couponCorePoint_tangent q e i
  unfold regularColor RibbonSurface.signedColor
  unfold RibbonSurface.couponCorePoint at *
  generalize G.surface.ends.symm (.coupon q e i) = a at *
  obtain ⟨b,k⟩ := a
  let d := (G.surface.tangent (G.surface.endCorePoint (b,k))).2
  change 0 < d ↔ k ≠ e at hs
  change d ≠ 0 at reg
  change (if 0 < G.surface.direction (.inl b) * d then SignedColor.up (G.bandColor b)
    else .down (G.bandColor b)) = _
  rcases lt_or_gt_of_ne reg with hn | hp <;>
    cases e <;> cases k <;> cases hb : (G.surface.band b).start <;>
    simp_all [RibbonSurface.direction] <;> linarith

private theorem eventually_inverse_admissible {f : ℝ → ℝ} {z d : ℝ} (side e : Base)
    (df : HasDerivAt f d z) (ne : d ≠ 0) (sg : 0 < d ↔ e ≠ side) (fz : f z = e.coordinate) :
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, f w ∈ Icc 0 1 := by
  have stable : ∀ᶠ w in 𝓝[≠] z, (0 < slope f z w ↔ e ≠ side) ∧ slope f z w ≠ 0 := by
    rcases lt_or_gt_of_ne ne with neg | pos
    · filter_upwards [df.tendsto_slope.eventually (gt_mem_nhds neg)] with w hw
      exact ⟨iff_of_false hw.not_gt (fun h ↦ neg.not_gt (sg.mpr h)),hw.ne⟩
    · filter_upwards [df.tendsto_slope.eventually (lt_mem_nhds pos)] with w hw
      exact ⟨iff_of_true hw (sg.mp pos),hw.ne'⟩
  have bound : ∀ᶠ w in 𝓝 z, e.coordinate - 1 < f w ∧ f w < e.coordinate + 1 :=
    (continuousAt_const.eventually_lt df.continuousAt (by rw [fz]; linarith)).and
      (df.continuousAt.eventually_lt continuousAt_const (by rw [fz]; linarith))
  filter_upwards [(eventually_nhdsWithin_iff.mp stable).filter_mono nhdsWithin_le_nhds,
    bound.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hs hb hw
  have nz : w ≠ z := by cases side; exact (show w < z from hw).ne; exact (show z < w from hw).ne'
  have h := hs nz
  rw [slope_def_field,fz] at h
  cases e <;> cases side <;>
    norm_num [Base.select,Base.coordinate,div_pos_iff,div_ne_zero_iff] at h hw hb ⊢ <;>
    grind only

/-- Height inverse through an incident end, with the parameter in the closed
band interval on the exterior side of the base. -/
private theorem IsGeneric.exists_couponCorePoint_height_inverse (hg : D.IsGeneric) (q : Fin G.surface.coupons)
    (side : Base) (i : Fin (G.surface.arity q side)) :
    let p := G.surface.couponCorePoint q side i
    let z := (D.frame q).baseHeight side
    let h := G.surface.heightFunction p.1
    ∃ f : ℝ → ℝ, ContinuousAt f z ∧ f z = p.2.val ∧
      (∀ᶠ u in 𝓝 p.2.val, f (h u) = u) ∧ (∀ᶠ w in 𝓝 z, h (f w) = w) ∧
      ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, f w ∈ Icc 0 1 := by
  let P := G.surface
  let p := P.couponCorePoint q side i
  let e := (P.ends.symm (.coupon q side i)).2
  let h := P.heightFunction p.1
  let z := (D.frame q).baseHeight side
  have hz : h e.coordinate = z := (D.couponCorePoint_location q side i).2
  have dh : HasStrictDerivAt h (P.tangent p).2 e.coordinate :=
    (P.deriv_heightFunction p) ▸ (P.contDiff_projectedCore p.1).snd.hasStrictDerivAt (by decide)
  have reg := hg.couponCorePoint_tangent q side i
  let f := dh.localInverse _ _ _ reg.1
  have df : HasDerivAt f (P.tangent p).2⁻¹ z := hz ▸ (dh.to_localInverse reg.1).hasDerivAt
  have left := dh.eventually_left_inverse reg.1
  have fz : f z = e.coordinate := hz ▸ left.self_of_nhds
  have right : ∀ᶠ w in 𝓝 z, h (f w) = w := by
    rw [← hz]
    exact dh.eventually_right_inverse reg.1
  exact ⟨f,df.continuousAt,fz,left,right,
    eventually_inverse_admissible side e df (inv_ne_zero reg.1) (inv_pos.trans reg.2) fz⟩

end Turaev94.RibbonGraphs.StandardProjection

namespace Turaev94.RibbonGraphs.RibbonSurface
open Set
open scoped ContDiff
variable {k l : ℕ} (G : RibbonSurface k l)
noncomputable section

/-- Band parameters lie in the closed interval. Every real angle parametrizes an annulus. -/
private def AdmissibleParameter : G.Strand → ℝ → Prop
  | .inl _, u => u ∈ Icc 0 1
  | .inr _, _ => True

/-- The core point given by a real lift, reducing annular angles to the fundamental interval. -/
private def corePointAt (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) : G.CorePoint :=
  ⟨r, match r with
    | .inl _ => ⟨u, hu⟩
    | .inr _ => ⟨toIcoMod zero_lt_one 0 u, toIcoMod_mem_Ico' zero_lt_one u⟩⟩

private theorem admissibleParameter_of_mem_Icc (r : G.Strand) {u : ℝ} (hu : u ∈ Icc 0 1) :
    G.AdmissibleParameter r u := by
  cases r
  · exact hu
  · trivial

private theorem coreParam_mem_Icc (p : G.CorePoint) : p.2.val ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨r | r, u⟩ := p
  · exact u.property
  · exact Ico_subset_Icc_self u.property

private theorem corePointAt_self (p : G.CorePoint) :
    G.corePointAt p.1 p.2.val (G.admissibleParameter_of_mem_Icc _ (G.coreParam_mem_Icc p)) = p := by
  obtain ⟨b | a, u⟩ := p
  · rfl
  · apply congrArg (fun t ↦ (⟨.inr a, t⟩ : G.CorePoint))
    apply Subtype.ext
    exact (toIcoMod_eq_self _).mpr (by rw [zero_add]; exact u.property)

private theorem periodic_core (a : Fin G.annuli) : Function.Periodic (G.coreCurve (.inr a)) 1 :=
  (G.annulus a).periodic (1/2) (by norm_num)

private theorem periodic_velocity (a : Fin G.annuli) :
    Function.Periodic (deriv (G.projectedCore (.inr a))) 1 := by
  have h : Function.Periodic (G.projectedCore (.inr a)) 1 :=
    fun u ↦ congrArg picture (G.periodic_core a u)
  exact fun u ↦ (deriv_comp_add_const _ 1 u).symm.trans (congrArg (fun f ↦ deriv f u) (funext h))

/-- The central curve is unchanged by reducing an angle to the fundamental interval. -/
private theorem coreCurve_corePointAt (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) :
    G.coreCurve r (G.corePointAt r u hu).2.val = G.coreCurve r u := by
  cases r with
  | inl => rfl
  | inr a => exact (G.periodic_core a).sub_zsmul_eq _

private theorem location_corePointAt (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) :
    G.location (G.corePointAt r u hu) = G.projectedCore r u :=
  congrArg picture (G.coreCurve_corePointAt r u hu)

private theorem tangent_corePointAt (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) :
    G.tangent (G.corePointAt r u hu) = deriv (G.projectedCore r) u := by
  cases r with
  | inl => rfl
  | inr a => exact (G.periodic_velocity a).sub_zsmul_eq _

/-- An integer shift takes a neighborhood of any real lift to a neighborhood of the
canonical parameter. This also applies to the upper endpoint of the closed angular interval. -/
private theorem exists_coreParam_shift (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) :
    ∃ shift : ℝ, u + shift = (G.corePointAt r u hu).2.val ∧
      (∀ v, G.coreCurve r (v + shift) = G.coreCurve r v) ∧
      ∀ v (hv : G.AdmissibleParameter r v), ∃ hw : G.AdmissibleParameter r (v + shift),
        G.corePointAt r (v + shift) hw = G.corePointAt r v hv := by
  cases r with
  | inl b =>
    exact ⟨0, add_zero _, fun v ↦ congrArg _ (add_zero v), fun v hv ↦ by
      have hw : G.AdmissibleParameter (.inl b) (v + 0) := (add_zero v).symm ▸ hv
      exact ⟨hw, congrArg (fun t ↦ (⟨.inl b, t⟩ : G.CorePoint)) (Subtype.ext (add_zero v))⟩⟩
  | inr a =>
    let n := toIcoDiv (zero_lt_one' ℝ) 0 u
    refine ⟨-(n • (1 : ℝ)), (sub_eq_add_neg ..).symm, fun v ↦ ?_, fun v _ ↦ ⟨trivial, ?_⟩⟩
    · simpa only [sub_eq_add_neg] using (G.periodic_core a).sub_zsmul_eq (x := v) n
    · apply congrArg (fun t ↦ (⟨.inr a, t⟩ : G.CorePoint))
      apply Subtype.ext
      simpa only [sub_eq_add_neg] using toIcoMod_sub_zsmul zero_lt_one 0 v n

end
end Turaev94.RibbonGraphs.RibbonSurface

namespace Turaev94.RibbonGraphs.RibbonSurface
open Set Filter
open scoped Topology
variable {k l : ℕ} (G : RibbonSurface k l)

/-- Horizontal velocity per unit of vertical velocity at a core point. -/
private noncomputable def heightSlope (p : G.CorePoint) : ℝ := (G.tangent p).1 / (G.tangent p).2

/-- A regular height inverse and the first derivative of its abscissa, with the
interval constraint on a band and the unrestricted angular lift on an annulus. -/
private theorem exists_regular_height_branch (p : G.CorePoint) (inter : G.InteriorParameter p)
    (reg : (G.tangent p).2 ≠ 0) :
    let z := (G.location p).2
    let h := G.heightFunction p.1
    ∃ f : ℝ → ℝ, f z = p.2.val ∧ ContinuousAt f z ∧
      HasDerivAt (fun w ↦ (G.projectedCore p.1 (f w)).1) (G.heightSlope p) z ∧
      (∀ᶠ u in 𝓝 p.2.val, f (h u) = u) ∧
      ∀ᶠ w in 𝓝 z, h (f w) = w ∧ G.AdmissibleParameter p.1 (f w) ∧
        (deriv (G.projectedCore p.1) (f w)).2 ≠ 0 ∧
        (0 < G.direction p.1 * (deriv (G.projectedCore p.1) (f w)).2 ↔
         0 < G.direction p.1 * (G.tangent p).2) := by
  let h := G.heightFunction p.1
  let z := (G.location p).2
  have dh : HasStrictDerivAt h (G.tangent p).2 p.2.val :=
    G.deriv_heightFunction p ▸ (G.contDiff_projectedCore p.1).snd.hasStrictDerivAt (by decide)
  let f := dh.localInverse _ _ _ reg
  have df : HasDerivAt f (G.tangent p).2⁻¹ z := (dh.to_localInverse reg).hasDerivAt
  have left := dh.eventually_left_inverse reg
  have fz : f z = p.2.val := left.self_of_nhds
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val
    ((G.contDiff_projectedCore p.1).differentiable (by decide) p.2.val).hasDerivAt
  have abscissa : HasDerivAt (fun w ↦ (G.projectedCore p.1 (f w)).1) (G.heightSlope p) z := by
    have dx' : HasDerivAt (fun u ↦ (G.projectedCore p.1 u).1) (G.tangent p).1 (f z) := fz ▸ dx
    rw [heightSlope,div_eq_mul_inv]
    exact dx'.comp z df
  have adm : ∀ᶠ u in 𝓝 p.2.val, G.AdmissibleParameter p.1 u := by
    obtain ⟨r | a,v⟩ := p
    · exact Icc_mem_nhds inter.1 inter.2
    · exact Eventually.of_forall fun _ ↦ trivial
  let v u := (deriv (G.projectedCore p.1) u).2
  have hc : Continuous v := (contDiff_infty_iff_deriv.mp (G.contDiff_projectedCore p.1)).2.continuous.snd
  let d := G.direction p.1
  have dn : d ≠ 0 := by
    obtain ⟨r | a,t⟩ := p <;> dsimp [d,direction] <;> split <;> norm_num
  have sign : ∀ᶠ u in 𝓝 p.2.val, 0 < d * v u ↔ 0 < d * v p.2.val := by
    have cv : Continuous (fun u ↦ d * v u) := continuous_const.mul hc
    rcases lt_or_gt_of_ne (mul_ne_zero dn reg) with hn | hp
    · exact (cv.continuousAt.eventually_lt continuousAt_const hn).mono
        fun _ hu ↦ iff_of_false hu.not_gt hn.not_gt
    · exact (continuousAt_const.eventually_lt cv.continuousAt hp).mono fun _ hu ↦ iff_of_true hu hp
  have near := adm.and ((hc.continuousAt.eventually_ne reg).and sign)
  have toParam : Tendsto f (𝓝 z) (𝓝 p.2.val) := fz ▸ df.continuousAt
  exact ⟨f,fz,df.continuousAt,abscissa,left,(dh.eventually_right_inverse reg).and
    (toParam.eventually near)⟩

/-- Compactness excludes other branches near a level covered by local inverses.
The exhaustion uses the three-dimensional cores and also applies to crossings. -/
private theorem eventually_height_branches_exhaust {ι : Type*} {z : ℝ} (point : ι → G.CorePoint)
    (cover : ∀ q : G.CorePoint, (G.location q).2 = z → ∃ i, point i = q)
    (f : ι → ℝ → ℝ) (left : ∀ i, ∀ᶠ u in 𝓝 (point i).2.val,
      f i (G.heightFunction (point i).1 u) = u) :
    ∀ᶠ w in 𝓝 z, ∀ p : G.CorePoint, (G.location p).2 = w →
      ∃ i, G.coreCurve p.1 p.2.val = G.coreCurve (point i).1 (f i w) := by
  let J := Icc (0 : ℝ) 1
  let height (r : G.Strand) (v : J) := G.heightFunction r v.val
  have near (r : G.Strand) : ∀ᶠ w in 𝓝 z, ∀ v : J, height r v = w →
      ∃ i, G.coreCurve r v.val = G.coreCurve (point i).1 (f i (height r v)) := by
    have closed : IsClosedMap (height r) :=
      ((G.contDiff_projectedCore r).snd.continuous.comp continuous_subtype_val).isClosedMap
    apply closed.eventually_nhds_fiber
    intro v hv
    let adm := G.admissibleParameter_of_mem_Icc r v.property
    let p := G.corePointAt r v.val adm
    have hz : (G.location p).2 = z := (congrArg Prod.snd (G.location_corePointAt r v adm)).trans hv
    obtain ⟨i,hi⟩ := cover p hz
    obtain ⟨j,hj,shift,_⟩ := G.exists_coreParam_shift r v adm
    have takeShift : Tendsto (fun a : J ↦ a.val + j) (𝓝 v) (𝓝 p.2.val) :=
      hj ▸ (continuous_subtype_val.add continuous_const).continuousAt
    have inverse := left i
    rw [hi] at inverse
    filter_upwards [takeShift.eventually inverse] with a ha
    refine ⟨i,?_⟩
    rw [hi, show height r a = G.heightFunction r (a.val + j) from
      (congrArg (fun x : Space ↦ x.2.2) (shift a)).symm]
    exact (shift a).symm.trans (congrArg (G.coreCurve r) ha.symm)
  filter_upwards [eventually_all.mpr near] with w hw p hp
  exact hp ▸ hw p.1 ⟨p.2.val,G.coreParam_mem_Icc p⟩ hp

end Turaev94.RibbonGraphs.RibbonSurface
