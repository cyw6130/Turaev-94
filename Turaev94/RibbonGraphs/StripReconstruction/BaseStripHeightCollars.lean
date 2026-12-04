/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainEdges
import Turaev94.RibbonGraphs.CategoryProofs.ChainStraightening
import Turaev94.RibbonGraphs.CategoryProofs.ChainVelocity

/-!
# Width-independent physical height on both free collars

A longitudinal change of material coordinates preserves the core as a curve.
The changes at the two free ends can be combined on one square. On a uniform
margin of either end physical height then depends only on material length.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

private noncomputable def composeFibers (g h : IntervalReparam) : IntervalReparam where
  toFun p := h.toFun (p.1,g.toFun p)
  smooth := h.smooth.comp (contDiff_fst.prodMk g.smooth)
  bijective x hx := (h.bijective x hx).comp (g.bijective x hx)
  positive x hx t ht := by
    have d (f : IntervalReparam) : Differentiable ℝ (fun z ↦ f.toFun (x,z)) :=
      (f.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
    exact ((d h _).hasDerivAt.comp t (d g t).hasDerivAt).deriv.symm ▸
      mul_pos (h.positive _ hx _ ((g.bijective x hx).mapsTo ht)) (g.positive _ hx _ ht)

private theorem exists_end_height_fiber (G : RibbonSurface k l) (nc : G.coupons = 0)
    (b : Fin G.bands) (edge : Base) :
    ∃ (g : IntervalReparam) (d : ℝ), 0 < d ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, 1/2 ≤ edge.atDistance t → g.toFun (x,t) = t) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, edge.atDistance t ≤ d →
        ((G.band b).param (x,g.toFun (x,t))).2.2 = ((G.band b).param (1/2,g.toFun (1/2,t))).2.2 := by
  let : IsEmpty (Fin G.coupons) := nc ▸ Fin.isEmpty
  obtain ⟨plane,i,he⟩ : ∃ (plane : Base) (i : Fin (plane.slots k l)), G.freeEnd plane i = (b,edge) := by
    cases h : G.ends (b,edge) with
    | input i => exact ⟨.bottom,i,G.ends.symm_apply_eq.mpr h.symm⟩
    | output i => exact ⟨.top,i,G.ends.symm_apply_eq.mpr h.symm⟩
    | coupon q => exact isEmptyElim q
  obtain ⟨M,_,all⟩ := G.exists_freeEnd_height_reparam plane i
  obtain ⟨f,d,pos,sm,hf⟩ := all M le_rfl
  let g : IntervalReparam := ⟨f,sm,fun x hx ↦ (hf x hx).1, fun x hx ↦ (hf x hx).2.1⟩
  refine ⟨g.fromBase edge,d,pos,?_,?_⟩
  · intro x hx t ht high
    change edge.atDistance (f (x,edge.atDistance t)) = t
    rw [(hf x hx).2.2.2 _ ⟨high,(edge.mapsTo_atDistance ht).2⟩,edge.atDistance_involutive]
  · intro x hx t ht small
    have hit (w : ℝ) (hw : w ∈ Icc 0 1) := (hf w hw).2.2.1 _ ⟨(edge.mapsTo_atDistance ht).1,small⟩
    apply plane.atDistance_involutive.injective
    have eq := (hit x hx).trans (hit (1/2) (by norm_num)).symm
    simpa only [RibbonSurface.inwardHeight,he,IntervalReparam.fromBase,g] using eq

/-- Reparametrize the length of a coupon-free band, preserving the width
coordinate. On both end margins its height agrees with its core height. -/
theorem RibbonSurface.exists_longitudinal_height_collars (G : RibbonSurface k l) (nc : G.coupons = 0)
    (b : Fin G.bands) :
    ∃ (g : IntervalReparam) (δ : ℝ), 0 < δ ∧ ∀ p ∈ unitSquare,
      (p.2 ≤ δ ∨ 1-δ ≤ p.2) →
      ((G.band b).param (p.1,g.toFun p)).2.2 = ((G.band b).param (1/2,g.toFun (1/2,p.2))).2.2 := by
  obtain ⟨lo,a,pa,fixLo,nearLo⟩ := exists_end_height_fiber G nc b .bottom
  obtain ⟨hi,c,pc,fixHi,nearHi⟩ := exists_end_height_fiber G nc b .top
  let δ := min (min a c) (1/2)
  have da : δ ≤ a := (min_le_left ..).trans (min_le_left ..)
  have dc : δ ≤ c := (min_le_left ..).trans (min_le_right ..)
  have dh : δ ≤ 1/2 := min_le_right ..
  have loId (x : ℝ) (hx : x ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) (h : 1/2 ≤ t) :
      lo.toFun (x,t) = t := fixLo x hx t ht (by simpa [Base.atDistance,Base.coordinate,Base.inwardSign] using h)
  have hiId (x : ℝ) (hx : x ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) (h : t ≤ 1/2) :
      hi.toFun (x,lo.toFun (x,t)) = lo.toFun (x,t) := by
    have small := (lo.strictMonoOn x hx).monotoneOn ht (show (1/2:ℝ) ∈ Icc 0 1 by norm_num) h
    rw [loId x hx _ (by norm_num) le_rfl] at small
    apply fixHi x hx _ ((lo.bijective x hx).mapsTo ht)
    simp [Base.atDistance,Base.coordinate,Base.inwardSign]
    linarith
  refine ⟨composeFibers lo hi,δ,lt_min (lt_min pa pc) (by norm_num),?_⟩
  rintro ⟨w,t⟩ ⟨hw,ht⟩ (bot|top)
  · change ((G.band b).param (w,hi.toFun (w,lo.toFun (w,t)))).2.2 = _
    simp only [composeFibers,hiId _ hw _ ht (bot.trans dh),hiId _ (by norm_num : (1/2:ℝ) ∈ Icc 0 1) _ ht (bot.trans dh)]
    exact nearLo _ hw _ ht (by simpa [Base.atDistance,Base.coordinate,Base.inwardSign] using bot.trans da)
  · have half : 1/2 ≤ t := by linarith
    simp only [composeFibers,loId _ hw _ ht half,loId _ (by norm_num : (1/2:ℝ) ∈ Icc 0 1) _ ht half]
    apply nearHi _ hw _ ht
    simp [Base.atDistance,Base.coordinate,Base.inwardSign]
    linarith

end Turaev94.RibbonGraphs
