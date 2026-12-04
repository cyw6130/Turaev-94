/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.SeamFraming
public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
import Turaev94.RibbonGraphs.ProjectionProofs.CollarTangents

/-!
# Localizing perturbations at critical core points

Along a flat attachment the width tangent is horizontal. Positivity of the
picture Jacobian forces nonzero height velocity in the length direction.
Consequently the compact critical locus misses the protected coupon columns
and both boundary planes, even for charts with slanted core parameters.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l) {F : Fin G.coupons → CouponFrame}

/-- All band ends meet their horizontal base with nonzero height velocity. -/
theorem deriv_heightFunction_ne_zero_at_end
    (flat : ∀ q, (F q).Realizes (G.coupon q)) (black : ∀ q, (G.coupon q).IsBlackboard)
    (b : Fin G.bands) (e : Base) : deriv (G.heightFunction (.inl b)) e.coordinate ≠ 0 := by
  cases he : G.ends (b,e) with
  | input i => exact G.deriv_heightFunction_ne_zero_of_free (Or.inl ⟨i,he⟩)
  | output i => exact G.deriv_heightFunction_ne_zero_of_free (Or.inr ⟨i,he⟩)
  | coupon q s i =>
    let B := G.band b
    let p : ℝ × ℝ := (1/2,e.coordinate)
    let L := fderiv ℝ B.param p
    have mid : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have height (u : ℝ) (hu : u ∈ Icc 0 1) : (B.param (u,e.coordinate)).2.2 = (F q).baseHeight s := by
      have hb : B.param (u,e.coordinate) ∈ (G.band b).base e := ⟨u,hu,rfl⟩
      rw [G.base_eq,he] at hb
      obtain ⟨v,hv,eq⟩ := hb
      have mem : B.param (u,e.coordinate) ∈ (G.coupon q).base s := ⟨v,
        ⟨(G.interval q s i).left_pos.le.trans hv.1,hv.2.trans (G.interval q s i).right_lt_one.le⟩,eq⟩
      exact ((flat q).2 s ▸ mem).2.2
    have eq : (fun u ↦ (B.param (u,e.coordinate)).2.2) =ᶠ[𝓝 (1/2 : ℝ)] fun _ ↦ (F q).baseHeight s := by
      filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)] with u hu
      exact height u hu
    let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have dw := (B.smooth.differentiable (by decide) (1/2,e.coordinate)).hasFDerivAt.comp_hasDerivAt (1/2 : ℝ)
      ((hasDerivAt_id (1/2 : ℝ)).prodMk (hasDerivAt_const (1/2 : ℝ) e.coordinate))
    have dv := (B.smooth.differentiable (by decide) (1/2,e.coordinate)).hasFDerivAt.comp_hasDerivAt e.coordinate
      ((hasDerivAt_const e.coordinate (1/2 : ℝ)).prodMk (hasDerivAt_id e.coordinate))
    have wz : (L (1,0)).2.2 = 0 :=
      (z.hasFDerivAt.comp_hasDerivAt _ dw).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)
    have vz : (L (0,1)).2.2 = deriv (G.heightFunction (.inl b)) e.coordinate :=
      (z.hasFDerivAt.comp_hasDerivAt _ dv).deriv.symm
    have pos := (G.eventually_band_jacobian_pos_at_ends black b e).self_of_nhds _ mid
    change 0 < (L (1,0)).1 * (L (0,1)).2.2 - (L (1,0)).2.2 * (L (0,1)).1 at pos
    intro h
    simp only [wz,vz,h,mul_zero,zero_mul,sub_zero,lt_self_iff_false] at pos

/-- Critical parameters of a graph with clean flat coupons are strictly
inside the slab and project outside all coupon rectangles. -/
theorem critical_interior_avoids_frames (flat : ∀ q, (F q).Realizes (G.coupon q))
    (black : ∀ q, (G.coupon q).IsBlackboard)
    (contacts : ∀ p q, G.location p ∈ (F q).rectangle ↔ G.AttachedAt p q)
    (p : G.CorePoint) (hz : (G.tangent p).2 = 0) :
    G.InteriorParameter p ∧ (G.location p).2 ∈ Ioo 0 1 ∧ ∀ q, G.location p ∉ (F q).rectangle := by
  have ends := G.deriv_heightFunction_ne_zero_at_end flat black
  have crit := (G.deriv_heightFunction p).trans hz
  have inner : G.InteriorParameter p := by
    obtain ⟨b | a,u⟩ := p
    · have hu : u.val ∈ Icc (0 : ℝ) 1 := u.property
      change deriv (G.heightFunction (.inl b)) u.val = 0 at crit
      exact ⟨hu.1.lt_of_ne (fun eq ↦ ends b .bottom (by rwa [← eq] at crit)),
        hu.2.lt_of_ne (fun eq ↦ ends b .top (by rwa [eq] at crit))⟩
    · trivial
  refine ⟨inner,G.core_height_interior inner,fun q hit ↦ ?_⟩
  have attached := (contacts p q).mp hit
  obtain ⟨b | a,u⟩ := p
  · obtain ⟨e,_,_,eq,_⟩ := attached
    change deriv (G.heightFunction (.inl b)) u.val = 0 at crit
    exact ends b e (by rwa [eq] at crit)
  · exact attached

/-- The ambient critical locus has a compact presentation using closed
fundamental intervals, including the repeated angular seam. -/
theorem isCompact_critical_core :
    IsCompact ((fun p : G.CorePoint ↦ G.coreCurve p.1 p.2.val) '' {p | (G.tangent p).2 = 0}) := by
  let S r := {u : ℝ | u ∈ Icc 0 1 ∧ (deriv (G.projectedCore r) u).2 = 0}
  have compact (r) : IsCompact (S r) := isCompact_Icc.inter_right (isClosed_eq
    ((G.contDiff_projectedCore r).continuous_deriv (by decide)).snd continuous_const)
  convert isCompact_iUnion (fun r ↦ (compact r).image (G.contDiff_coreCurve r).continuous) using 1
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact mem_iUnion.mpr ⟨p.1,p.2.val,⟨G.coreParam_mem_Icc p,hp⟩,rfl⟩
  · intro hx
    obtain ⟨r,u,⟨hu,hz⟩,rfl⟩ := mem_iUnion.mp hx
    let p := G.corePointAt r u (G.admissibleParameter_of_mem_Icc r hu)
    exact ⟨p,(congrArg Prod.snd (G.tangent_corePointAt ..)).trans hz,G.coreCurve_corePointAt ..⟩

end Turaev94.RibbonGraphs.RibbonSurface
