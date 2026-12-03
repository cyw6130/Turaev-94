/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CouponCutsFibers
public import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The inverse height branch at an attached end

The contact condition puts nearby interior band parameters outside the coupon.
At a regular endpoint this determines the sign of height velocity and selects
the half of the inverse branch lying in the band. The incident orientation
then reads the signed port color of the coupon.
-/

@[expose] public section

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
theorem IsGeneric.couponCorePoint_tangent (hg : D.IsGeneric) (q : Fin G.surface.coupons)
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
theorem IsGeneric.regularColor_couponCorePoint (hg : D.IsGeneric) (q : Fin G.surface.coupons)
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
theorem IsGeneric.exists_couponCorePoint_height_inverse (hg : D.IsGeneric) (q : Fin G.surface.coupons)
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
