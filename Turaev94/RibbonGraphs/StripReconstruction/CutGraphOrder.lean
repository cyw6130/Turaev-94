/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutCharts
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Turaev94.RibbonGraphs.Soundness.LocalFlattening
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Order of the branches in a regular cut slab

The blackboard projection is locally injective in the two strip parameters.
Restricting to a common smaller width and height window gives an injective width
coordinate along each level and keeps distinct branches in their original order.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function CategoryTheory StandardProjection
open scoped Topology ContDiff

private theorem exists_injOn_picture {P : SmoothPatch} (hb : P.IsBlackboard)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ U ∈ 𝓝 q, InjOn (picture ∘ P.param) U := by
  have sm : ContDiff ℝ ∞ (picture ∘ P.param) := P.smooth.fst.prodMk P.smooth.snd.snd
  obtain ⟨L,hL⟩ := hb.isInvertible_fderiv_picture hq
  have hd : HasFDerivAt (picture ∘ P.param) L.toContinuousLinearMap q :=
    hL.symm ▸ ((sm.differentiable (by decide)) q).hasFDerivAt
  let e := sm.contDiffAt.toOpenPartialHomeomorph _ hd (by decide)
  exact ⟨e.source,e.open_source.mem_nhds (sm.contDiffAt.mem_toOpenPartialHomeomorph_source hd _),e.injOn⟩

namespace StandardProjection.SlicedProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem exists_injOn_strip_picture (D : StandardProjection G) (p : G.surface.CorePoint) :
    ∃ U ∈ 𝓝 ((1/2:ℝ),p.2.val), InjOn (picture ∘ G.surface.stripParam p.1) U := by
  obtain ⟨j|j,t⟩ := p
  · exact exists_injOn_picture (D.band_blackboard j) ⟨by norm_num,t.property⟩
  · obtain ⟨U,hU,inj⟩ := exists_injOn_picture (D.annulus_blackboard j)
      (q := (t.val,1/2)) ⟨⟨t.property.1,t.property.2.le⟩,by norm_num⟩
    exact ⟨Prod.swap ⁻¹' U,continuous_swap.continuousAt.preimage_mem_nhds hU,
      inj.comp Prod.swap_injective.injOn (fun _ h ↦ h)⟩

/-- A uniform window in the width and height variables in which equal picture
points on the same graph have equal widths, and distinct graphs remain in order. -/
theorem exists_ordered_cut_window (d : D.SlicedProjection)
    (v : (i : d.CutIndex) → d.CutBranch i → ℝ × ℝ → ℝ)
    (center : ∀ i (p : d.CutBranch i), v i p (1/2,d.cutHeight i) = p.val.2.val)
    (continuous : ∀ i p, ContinuousAt (v i p) (1/2,d.cutHeight i)) :
    let point (i) (p : d.CutBranch i) (q : ℝ × ℝ) :=
      G.surface.stripParam p.val.1 (q.1,v i p q)
    ∃ δ > 0, ∀ i,
      (∀ (p : d.CutBranch i), ∀ q ∈ Metric.closedBall ((1/2:ℝ),d.cutHeight i) δ,
        ∀ a ∈ Metric.closedBall ((1/2:ℝ),d.cutHeight i) δ,
          picture (point i p q) = picture (point i p a) → q.1 = a.1) ∧
      ∀ (p r : d.CutBranch i), (G.surface.location p.val).1 < (G.surface.location r.val).1 →
        ∀ q ∈ Metric.closedBall ((1/2:ℝ),d.cutHeight i) δ,
        ∀ a ∈ Metric.closedBall ((1/2:ℝ),d.cutHeight i) δ, (point i p q).1 < (point i r a).1 := by
  intro point
  classical
  let origin (i : d.CutIndex) := ((1/2:ℝ),d.cutHeight i)
  let param (i) (p : d.CutBranch i) (q : ℝ × ℝ) := (q.1,v i p q)
  have cp (i) (p : d.CutBranch i) : ContinuousAt (param i p) (origin i) :=
    continuousAt_fst.prodMk (continuous i p)
  have cx (i) (p : d.CutBranch i) : ContinuousAt (fun q ↦ (point i p q).1) (origin i) :=
    ((G.surface.contDiff_stripParam p.val.1).continuous.continuousAt.comp (cp i p)).fst
  have x0 (i) (p : d.CutBranch i) : (point i p (origin i)).1 = (G.surface.location p.val).1 := by
    dsimp only [point,origin]
    rw [center,G.surface.stripParam_core]
    rfl
  have same (i) (p : d.CutBranch i) :
      ∃ ε > 0, ∀ q ∈ Metric.closedBall (origin i) ε, ∀ a ∈ Metric.closedBall (origin i) ε,
        picture (point i p q) = picture (point i p a) → q.1 = a.1 := by
    obtain ⟨U,hU,inj⟩ := exists_injOn_strip_picture D p.val
    have atOrigin : param i p (origin i) = ((1/2:ℝ),p.val.2.val) := Prod.ext rfl (center i p)
    obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp ((cp i p).preimage_mem_nhds (atOrigin.symm ▸ hU))
    have small := Metric.closedBall_subset_ball (half_lt_self pos) (x := origin i)
    refine ⟨ε/2,half_pos pos,fun q hq a ha eq ↦ ?_⟩
    change (param i p q).1 = (param i p a).1
    exact congrArg Prod.fst (inj (sub (small hq)) (sub (small ha)) eq)
  have apart (i) (p r : d.CutBranch i) :
      ∃ ε > 0, (G.surface.location p.val).1 < (G.surface.location r.val).1 →
        ∀ q ∈ Metric.closedBall (origin i) ε, ∀ a ∈ Metric.closedBall (origin i) ε,
          (point i p q).1 < (point i r a).1 := by
    by_cases lt : (G.surface.location p.val).1 < (G.surface.location r.val).1
    · obtain ⟨m,hl,hr⟩ := exists_between lt
      obtain ⟨u,hu,sl⟩ := Metric.mem_nhds_iff.mp ((cx i p).preimage_mem_nhds
        (Iio_mem_nhds (lt_of_eq_of_lt (x0 i p) hl)))
      obtain ⟨w,hw,sr⟩ := Metric.mem_nhds_iff.mp ((cx i r).preimage_mem_nhds
        (Ioi_mem_nhds (lt_of_lt_of_eq hr (x0 i r).symm)))
      refine ⟨min u w / 2,half_pos (lt_min hu hw),fun _ _ hq _ ha ↦ ?_⟩
      have small := half_lt_self (lt_min hu hw)
      exact (sl (Metric.closedBall_subset_ball (small.trans_le (min_le_left ..)) hq) :
        (point i p _).1 < m).trans (sr (Metric.closedBall_subset_ball (small.trans_le (min_le_right ..)) ha))
    · exact ⟨1,zero_lt_one,fun h ↦ (lt h).elim⟩
  let fiber (i) : Finite (d.CutBranch i) := (d.generic.finite_level (d.cutHeight i)).to_subtype
  have bound {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
      ∃ a > 0, ∀ i, a ≤ f i := by
    obtain ⟨a,ha,all⟩ := (finite_range f).isCompact.exists_forall_le' continuous_id.continuousOn
      (by rintro _ ⟨i,rfl⟩; exact hf i)
    exact ⟨a,ha,fun i ↦ all _ (mem_range_self i)⟩
  choose ε pos inj using fun j : (i : d.CutIndex) × d.CutBranch i ↦ same j.1 j.2
  choose η pos' sep using fun j : (i : d.CutIndex) × d.CutBranch i × d.CutBranch i ↦ apart j.1 j.2.1 j.2.2
  obtain ⟨a,ha,low⟩ := bound ε pos
  obtain ⟨b,hb,low'⟩ := bound η pos'
  refine ⟨min a b,lt_min ha hb,fun i ↦ ⟨?_,?_⟩⟩
  · intro p q hq r hr
    have sub := Metric.closedBall_subset_closedBall ((min_le_left a b).trans (low ⟨i,p⟩)) (x := origin i)
    exact inj ⟨i,p⟩ _ (sub hq) _ (sub hr)
  · intro p r h q hq w hw
    have sub := Metric.closedBall_subset_closedBall ((min_le_right a b).trans (low' ⟨i,p,r⟩)) (x := origin i)
    exact sep ⟨i,p,r⟩ h _ (sub hq) _ (sub hw)

end StandardProjection.SlicedProjection

end Turaev94.RibbonGraphs
