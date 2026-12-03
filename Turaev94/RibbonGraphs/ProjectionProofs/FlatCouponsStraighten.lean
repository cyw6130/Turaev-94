/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsShrink
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Straightening the germ of a coupon chart

A path of invertible derivatives at the marked center suffices to transport the
germ by a slab isotopy. Combining affine linearization at the center with a prior
contraction places the whole marked coupon in its affine tangent plane.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

namespace AmbientIsotopy

private def StationaryOff (I : AmbientIsotopy) (U : Set Space) :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab, x ∉ U → I.forward (t,x) = x

private theorem StationaryOff.symm {I : AmbientIsotopy} {U : Set Space} (h : StationaryOff I U) :
    StationaryOff I.symm U := by
  intro t ht x hx hu
  have hi := I.left_inv t ht x hx
  rwa [h t ht x hx hu] at hi

private theorem StationaryOff.trans {I J : AmbientIsotopy} {U : Set Space}
    (h : StationaryOff I U) (g : StationaryOff J U) : StationaryOff (I.trans J) U := by
  intro t ht x hx hu
  change J.forward (t,I.forward (t,x)) = x
  rw [h t ht x hx hu,g t ht x hx hu]

/-- Extend a smooth path of germs to an ambient isotopy, supported in an open set
containing the path of centers. Each derivative needs to be invertible only at the center. -/
theorem exists_eq_germ_of_chart_path {f : ℝ → Space → Space}
    (hf : ContDiff ℝ ∞ (uncurry f)) {p : Space} {U : Set Space} (hU : IsOpen U)
    (hs : ∀ x ∈ U, x.2.2 ∈ Ioo (0 : ℝ) 1)
    (center : ∀ t ∈ Icc (0 : ℝ) 1, f t p ∈ U)
    (regular : ∀ t ∈ Icc (0 : ℝ) 1, (fderiv ℝ (f t) p).IsInvertible) :
    ∃ I : AmbientIsotopy, (∀ᶠ x in 𝓝 p, I.endpoint (f 0 x) = f 1 x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab, x ∉ U → I.forward (t,x) = x := by
  let J := Icc (0 : ℝ) 1
  have smooth (t : ℝ) : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  have inSlab (t : J) : ∀ᶠ x in 𝓝 p, f t x ∈ slab :=
    ((smooth t).continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (center t t.property))
      : (f t) ⁻¹' U ∈ 𝓝 p) |> fun h ↦ mem_of_superset h (fun y hy ↦
        (show f t y ∈ slab from ⟨(hs (f t y) hy).1.le,(hs (f t y) hy).2.le⟩))
  let R (t v : J) := ∃ I : AmbientIsotopy, (∀ᶠ x in 𝓝 p, I.endpoint (f t x) = f v x) ∧
    StationaryOff I U
  have trans {t v w : J} (a : R t v) (b : R v w) : R t w := by
    obtain ⟨I,i,hi⟩ := a
    obtain ⟨A,j,hj⟩ := b
    refine ⟨I.trans A,?_,hi.trans hj⟩
    filter_upwards [i,j] with x hx hy
    exact (congrArg A.endpoint hx).trans hy
  have symm {t v : J} (a : R t v) : R v t := by
    obtain ⟨I,i,hi⟩ := a
    refine ⟨I.symm,?_,hi.symm⟩
    filter_upwards [i,inSlab t] with x hx hslab
    rw [← hx]
    exact I.leftInvOn_endpoint hslab
  have localStep (t : J) : ∀ᶠ v in 𝓝 t, R t v := by
    obtain ⟨L, eq⟩ := regular t t.property
    have d : HasStrictFDerivAt (f t) (L : Space →L[ℝ] Space) p :=
      eq.symm ▸ (smooth t).hasStrictFDerivAt (by decide)
    let B := {x | (fderiv ℝ (f t) x).IsInvertible} ∩ (f t) ⁻¹' U
    have op : IsOpen B := (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      ((smooth t).continuous_fderiv (by simp))).inter (hU.preimage (smooth t).continuous)
    let e := (d.toOpenPartialHomeomorph (f t)).restr B
    have src : e.source = (d.toOpenPartialHomeomorph (f t)).source ∩ B :=
      OpenPartialHomeomorph.restr_source' _ _ op
    have mem : p ∈ e.source := src ▸ ⟨d.mem_toOpenPartialHomeomorph_source,
      regular t t.property,center t t.property⟩
    have tar : e.target ⊆ U := by
      intro y hy
      have h := (src ▸ e.map_target hy).2.2
      exact (e.right_inv hy) ▸ h
    have inverse : ContDiffOn ℝ ∞ e.symm e.target := by
      intro y hy
      obtain ⟨L',hL'⟩ := (show e.symm y ∈ B from (src ▸ e.map_target hy).2).1
      exact (e.contDiffAt_symm hy (hL'.symm ▸ ((smooth t).differentiable (by decide) _).hasFDerivAt)
        (smooth t).contDiffAt).contDiffWithinAt
    obtain ⟨r,hr,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds mem)
    let g (a : ℝ) := f (t.val+a)
    have sg : ContDiff ℝ ∞ (uncurry g) := hf.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
    have base : EqOn (g 0) e e.source := fun x _ ↦ by change f (t.val+0) x = f t.val x; rw [add_zero]
    have step := eventually_exists_eqOn_chart e inverse (fun y hy ↦ hs y (tar hy))
      (isCompact_closedBall p r) inside sg base
    have near : Tendsto (fun v : J ↦ v.val-t.val) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self] using (continuous_subtype_val.continuousAt (x := t)).tendsto.sub_const t.val
    filter_upwards [near.eventually step] with v ⟨I, hi, fix⟩
    refine ⟨I,?_,fun z _ x _ hx ↦ fix z x (fun h ↦ hx (tar h))⟩
    filter_upwards [Metric.closedBall_mem_nhds p hr] with x hx
    have out := hi x hx
    change I.endpoint (f t x) = f (t.val+(v.val-t.val)) x at out
    simpa only [add_sub_cancel] using out
  let lo : J := ⟨0,le_rfl,zero_le_one⟩
  let top : J := ⟨1,zero_le_one,le_rfl⟩
  have loc : IsLocallyConstant (R lo) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    filter_upwards [localStep t] with v hv
    exact propext ⟨fun h ↦ trans h (symm hv),fun h ↦ trans h hv⟩
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have refl : R lo lo := ⟨.refl,Eventually.of_forall (fun _ ↦ rfl),fun _ _ _ _ _ ↦ rfl⟩
  exact (loc.apply_eq_of_preconnectedSpace lo top).mp refl

end AmbientIsotopy

end Turaev94.RibbonGraphs
