/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.BoundaryTangent
public import Turaev94.RibbonGraphs.CategoryLaws.PieceCollars
import Turaev94.RibbonGraphs.CategoryLaws.RibbonFamilies
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Piece markings in the new boundary coordinates

A height change supported in the free collar transports the oriented
bands to themselves at every positive inward height. Annuli and coupons
lie entirely outside the region where the coordinate changes.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

/-- On this collar the oriented bands are exactly the marked standard slots. -/
def RibbonSurface.HasPieceCollar (G : RibbonSurface k l) (e : Base) (D : ℝ) : Prop :=
  ∀ p : Space, p ∈ slab → e.inwardHeight p.2.2 < D →
    (∀ b w, (p,w) ∈ (G.band b).orientedSupport ↔ G.bandSlot e b p.1 p.2.1 w.2.1) ∧
    (∀ a, p ∉ (G.annulus a).support) ∧ ∀ q, p ∉ (G.coupon q).support

theorem RibbonSurface.exists_hasPieceCollar (G : RibbonSurface k l) (e : Base) :
    ∃ D > 0, G.HasPieceCollar e D := by
  obtain ⟨D,hD,_,h⟩ := G.exists_piece_collar e
  exact ⟨D,hD,fun p hp near ↦ h p hp ((e.inwardHeight_eq_abs hp) ▸ near)⟩

/-- Conditions on the positive part of a height coordinate and its unchanged exterior. -/
structure IsCollarCoordinate (f : ℝ → ℝ) (d : ℝ) : Prop where
  slab : MapsTo f (Icc 0 1) (Icc 0 1)
  positive : ∀ z > 0, 0 < f z
  inside : ∀ z ∈ Icc 0 d, f z ≤ d
  outside : ∀ z, d ≤ z → f z = z
  differentiable : ∀ z > 0, DifferentiableAt ℝ f z

theorem isCollarCoordinate_down {d : ℝ} (hd : 0 < d) (d1 : d ≤ 1) : IsCollarCoordinate (collarDown d) d := by
  refine ⟨fun _ ↦ collarDown_mem hd d1,fun _ ↦ collarDown_pos hd,?_,fun _ ↦ collarDown_outer hd,fun z _ ↦
    (smooth_collarDown d).differentiable (by decide) z⟩
  intro z hz
  calc collarDown d z ≤ collarDown d d := (collarDown_strictMonoOn hd).monotoneOn hz.1 hd.le hz.2
       _ = d := collarDown_outer hd le_rfl

theorem isCollarCoordinate_up {d : ℝ} (hd : 0 < d) (d1 : d ≤ 1) : IsCollarCoordinate (collarUp hd) d := by
  refine ⟨fun _ ↦ collarUp_mem hd d1,fun _ ↦ collarUp_pos hd,?_,fun _ ↦ collarUp_outer hd,fun z hz ↦
    (contDiffAt_collarUp hd hz).differentiableAt (by decide)⟩
  intro z hz
  by_contra! bad
  have eq := (collarDown_outer hd bad.le).symm.trans (collarDown_up hd hz.1)
  linarith [hz.2]

theorem Base.mapInward_germ {f : ℝ → ℝ} {d : ℝ} (e : Base) (h : IsCollarCoordinate f d)
    (p : Space) (far : d < e.inwardHeight p.2.2) : e.mapInward f =ᶠ[𝓝 p] id := by
  have c : Continuous (fun p : Space ↦ e.inwardHeight p.2.2) := e.continuous_inwardHeight.comp continuous_snd.snd
  filter_upwards [continuousAt_const.eventually_lt c.continuousAt far] with q hq
  exact Prod.ext rfl (Prod.ext rfl ((congrArg e.inwardHeight (h.outside _ hq.le)).trans (e.inwardHeight_involutive _)))

theorem RibbonSurface.HasPieceCollar.band_tangent {G : RibbonSurface k l} {e : Base} {D d : ℝ}
    (collar : G.HasPieceCollar e D) (small : d < D) {f : ℝ → ℝ} (h : IsCollarCoordinate f d)
    (i : Fin G.bands) (p v : Space) (hp : (p,v) ∈ (G.band i).orientedSupport) (pos : 0 < e.inwardHeight p.2.2) :
    mapPointTangent (e.mapInward f) (p,v) ∈ (G.band i).orientedSupport := by
  have hs := G.in_slab p (G.band_subset i ((G.band i).fst_mem_of_mem_orientedSupport hp))
  by_cases far : d < e.inwardHeight p.2.2
  · have eq := e.mapInward_germ h p far
    have df := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id] at df
    simpa only [mapPointTangent,eq.eq_of_nhds,df,ContinuousLinearMap.id_apply,id_eq] using hp
  · have near := le_of_not_gt far
    let q := e.mapInward f p
    have qn : e.inwardHeight q.2.2 ≤ d := (e.mapInward_height ..) ▸ h.inside _ ⟨pos.le,near⟩
    have qs := e.mapInward_slab h.slab hs
    apply ((collar q qs (qn.trans_lt small)).1 i _).mpr
    have depth := e.mapInward_depth f p v (h.differentiable _ pos)
    change G.bandSlot e i p.1 p.2.1 (fderiv ℝ (e.mapInward f) p v).2.1
    rw [depth]
    exact ((collar p hs (near.trans_lt small)).1 i v).mp hp

end Turaev94.RibbonGraphs

