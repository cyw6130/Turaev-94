/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.SlotEdges
public import Turaev94.RibbonGraphs.CategoryLaws.RibbonFamilies
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Mathlib.Topology.Connected.Clopen

/-!
# Height invariance of the directed ribbon sides in open collars

The two lateral arcs of a band are disjoint compact sets. A connected
vertical line segment on a physical slot edge stays on the same one of
these arcs throughout a free collar.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set

theorem Band.disjoint_sides (B : Band) : Disjoint B.directedSide B.oppositeSide := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have both := B.embedding 
    (show (if B.start = .bottom then (0:ℝ) else 1,y) ∈ unitSquare from ⟨by split_ifs <;> norm_num,hy⟩)
    (show (if B.start = .bottom then (1:ℝ) else 0,x) ∈ unitSquare from ⟨by split_ifs <;> norm_num,hx⟩) he
  have wrong := congrArg Prod.fst both
  split_ifs at wrong <;> norm_num at wrong

private theorem vertical_segment_on_side (B : Band) (x y z w : ℝ)
    (cover : ∀ h ∈ uIcc z w, (x,y,h) ∈ B.directedSide ∪ B.oppositeSide)
    (hz : (x,y,z) ∈ B.directedSide) : (x,y,w) ∈ B.directedSide := by
  let edge (h : ℝ) : Space := (x,y,h)
  have ce : Continuous edge := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have line := (isConnected_Icc (min_le_max (a := z) (b := w))).image edge ce.continuousOn
  have closed (c : ℝ) : IsClosed ((fun h : ℝ ↦ B.param (c,h)) '' Icc 0 1) :=
    (isCompact_Icc.image (B.smooth.continuous.comp (continuous_const.prodMk continuous_id))).isClosed
  have incl : edge '' uIcc z w ⊆ B.directedSide ∪ B.oppositeSide := image_subset_iff.mpr cover
  obtain hl|hr := isPreconnected_iff_subset_of_disjoint_closed.mp line.isPreconnected
    B.directedSide B.oppositeSide (closed _) (closed _) incl (by rw [B.disjoint_sides.inter_eq,inter_empty])
  · exact hl (mem_image_of_mem edge right_mem_uIcc)
  · exact (disjoint_left.mp B.disjoint_sides hz (hr (mem_image_of_mem edge left_mem_uIcc))).elim

/-- The complete set of designated ribbon sides is constant in height in the open free collar. -/
theorem RibbonSurface.exists_ribbonSides_collar (G : RibbonSurface k l) (e : Base) :
    ∃ d > 0, ∀ (x y z w : ℝ), z ∈ Ioo 0 1 → w ∈ Ioo 0 1 →
      |z-e.coordinate| < d → |w-e.coordinate| < d →
      ((x,y,z) ∈ G.ribbonSides ↔ (x,y,w) ∈ G.ribbonSides) := by
  obtain ⟨c,hc,slots⟩ := G.exists_collar_at_plane e
  choose as ha edges using G.exists_freeEnd_edge_collar e
  choose bs hb incidence using G.exists_freeEnd_collar e
  let width (i : Fin (e.slots k l)) := min (as i) (bs i)
  obtain ⟨d,hd,wmin⟩ := isCompact_univ.exists_forall_le' (continuous_of_discreteTopology (f := width)).continuousOn
    (fun i _ ↦ lt_min (ha i) (hb i))
  let δ := min c d
  have step (x y z w : ℝ) (hz : z ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1) (ez : |z-e.coordinate| < δ)
      (ew : |w-e.coordinate| < δ) (h : (x,y,z) ∈ G.ribbonSides) : (x,y,w) ∈ G.ribbonSides := by
    let p : Space := (x,y,z)
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hsup := G.ribbonSide_subset j hj
    have hs : p ∈ G.support := G.ribbonPatch_subset j hsup
    obtain ⟨i,hi⟩ := (slots p ⟨hz.1.le,hz.2.le⟩ (ez.le.trans (min_le_left ..))).mp hs
    have da : δ ≤ as i := (min_le_right ..).trans ((wmin i trivial).trans (min_le_left ..))
    have db : δ ≤ bs i := (min_le_right ..).trans ((wmin i trivial).trans (min_le_right ..))
    have inc := incidence i p ⟨hz.1.le,hz.2.le⟩ (ez.le.trans db) hi
    obtain j|j := j
    · have eq := inc.2.1 j hsup
      subst j
      have edge := (edges i p hz (ez.trans_le da) hi).mp (Or.inl hj)
      have hline (a : ℝ) (inSeg : a ∈ uIcc z w) :
          (x,y,a) ∈ (G.band (G.freeEnd e i).1).directedSide ∪ (G.band (G.freeEnd e i).1).oppositeSide := by
        have bounds : a ∈ Ioo 0 1 := ⟨(lt_min hz.1 hw.1).trans_le inSeg.1,inSeg.2.trans_lt (max_lt hz.2 hw.2)⟩
        have near : |a-e.coordinate| < δ := by
          obtain ⟨z₁,z₂⟩ := abs_lt.mp ez
          obtain ⟨w₁,w₂⟩ := abs_lt.mp ew
          apply abs_lt.mpr
          exact ⟨by linarith [(lt_min (show e.coordinate-δ < z by linarith) (show e.coordinate-δ < w by linarith)).trans_le inSeg.1],
            by linarith [inSeg.2.trans_lt (max_lt (show z < e.coordinate+δ by linarith) (show w < e.coordinate+δ by linarith))]⟩
        exact (edges i (x,y,a) bounds (near.trans_le da) ((mem_standardInterval_change_height i x y z a).mp hi)).mpr edge
      exact mem_iUnion.mpr ⟨.inl _,vertical_segment_on_side _ x y z w hline hj⟩
    · exact (inc.2.2.1 j hsup).elim
  exact ⟨δ,lt_min hc hd,fun x y z w hz hw ez ew ↦ ⟨step x y z w hz hw ez ew,step x y w z hw hz ew ez⟩⟩

end Turaev94.RibbonGraphs

