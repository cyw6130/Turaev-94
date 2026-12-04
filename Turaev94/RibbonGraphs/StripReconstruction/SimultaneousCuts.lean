/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutHeights
public import Turaev94.RibbonGraphs.Soundness.SlicedLift
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets

/-!
# Simultaneous depth flattening on all internal cuts

Local motions have support in disjoint open gaps. Their sum agrees with the
chosen motion near each cut and fixes every coupon frame. For the single
resulting sliced representative, one positive chart radius works on all
band and annulus branches at every chosen level.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory StandardProjection
open scoped Topology ContDiff

noncomputable section

private theorem finite_lower_bound {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε > 0, ∀ i, ε ≤ f i := by
  obtain ⟨ε, hε, le⟩ := (Set.finite_range f).isCompact.exists_forall_le'
    continuous_id.continuousOn (by rintro _ ⟨i, rfl⟩; exact hf i)
  exact ⟨ε, hε, fun i ↦ le _ (Set.mem_range_self i)⟩

private def sumMotion {ι : Type*} [Fintype ι] (m : ι → DepthTranslation) : DepthTranslation where
  offset y := ∑ i, (m i).offset y
  smooth := ContDiff.sum fun i _ ↦ (m i).smooth
  collars := by
    choose δ pos fixes using fun i ↦ (m i).collars
    obtain ⟨ε, hε, lower⟩ := finite_lower_bound δ pos
    refine ⟨ε, hε, fun x z hz ↦ Finset.sum_eq_zero fun i _ ↦ fixes i x z ?_⟩
    exact hz.imp (fun h ↦ h.trans_le (lower i))
      (fun h ↦ lt_of_le_of_lt (sub_le_sub_left (lower i) 1) h)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

namespace StandardProjection.SlicedProjection

/-- One relative ambient motion makes the ribbon planar on uniform chart neighborhoods
of every core intersection with every internal cut. -/
theorem exists_slicedLift_flat_at_cutHeights (d : D.SlicedProjection) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (e : E.SlicedProjection),
      d.realization = e.realization ∧ d.readWord = e.readWord ∧
      ∃ ε > 0, ∀ i : d.CutIndex, ∀ p : G.surface.CorePoint,
        (G.surface.location p).2 = d.cutHeight i →
        ∀ q ∈ Metric.closedBall (G.surface.chartParameter p) ε,
          (b.isotopy.endpoint ((G.surface.strandPatch p.1).param q)).2.1 = 0 := by
  classical
  let U (i : d.CutIndex) := (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' d.cutGap i
  have openU (i) : IsOpen (U i) := isOpen_Ioo.preimage continuous_snd
  have atCut (i) (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = d.cutHeight i) :
      U i ∈ 𝓝 (G.surface.location p) :=
    (openU i).mem_nhds (show (G.surface.location p).2 ∈ d.cutGap i by rw [hp]; exact d.cutHeight_mem_cutGap i)
  choose m support flat using fun i ↦ d.generic.exists_flattening_at_cut
    (d.cutGap_subset_interior i (d.cutHeight_mem_cutGap i))
    (d.not_mem_event_interval_of_mem_cutGap i (d.cutHeight_mem_cutGap i)) (atCut i)
  let b := sumMotion m
  have fixed (q) (y) (hy : y ∈ (D.frame q).rectangle) : b.offset y = 0 := by
    change ∑ i, (m i).offset y = 0
    apply Finset.sum_eq_zero
    intro i _
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact d.not_mem_event_interval_of_mem_cutGap i (support i hm) (.coupon q) trivial hy.2
  let E := b.projectionOfFixedFrames D fixed
  obtain ⟨e, hr, hw⟩ := b.exists_slicedLift E d
  let fiber (i : d.CutIndex) := {p : G.surface.CorePoint | (G.surface.location p).2 = d.cutHeight i}
  have inst (i : d.CutIndex) : Finite (fiber i) := (d.generic.finite_level (d.cutHeight i)).to_subtype
  let F := (i : d.CutIndex) × fiber i
  have localFlat (v : F) :
      ∀ᶠ q in 𝓝 (G.surface.chartParameter v.2.val),
        (b.isotopy.endpoint ((G.surface.strandPatch v.2.val.1).param q)).2.1 = 0 := by
    obtain ⟨i, p, hp⟩ := v
    have vanishes (y : ℝ × ℝ) (hy : y ∈ U i) : b.offset y = (m i).offset y := by
      change ∑ j, (m j).offset y = (m i).offset y
      apply Finset.sum_eq_single i
      · intro j _ hji
        apply image_eq_zero_of_notMem_tsupport
        exact fun hj ↦ disjoint_left.mp (d.pairwise_disjoint_cutGap hji) (support j hj) hy
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    let P := G.surface.strandPatch p.1
    have cont : Continuous (picture ∘ P.param) := (continuous_fst.prodMk continuous_snd.snd).comp P.smooth.continuous
    have center : picture (P.param (G.surface.chartParameter p)) = G.surface.location p :=
      congrArg picture (G.surface.param_chartParameter p)
    have near : U i ∈ 𝓝 ((picture ∘ P.param) (G.surface.chartParameter p)) :=
      show U i ∈ 𝓝 (picture (P.param _)) by rw [center]; exact atCut i p hp
    filter_upwards [cont.continuousAt.preimage_mem_nhds near, flat i p hp] with q hq hflat
    change (P.param q).2.1 + 1 * b.offset (picture (P.param q)) = 0
    rw [vanishes (picture (P.param q)) hq]
    exact hflat
  choose r pos good using fun v ↦ Metric.mem_nhds_iff.mp (localFlat v)
  obtain ⟨η, hη, lower⟩ := finite_lower_bound r pos
  refine ⟨b, E, e, hr, hw, η / 2, half_pos hη, fun i p hp q hq ↦ ?_⟩
  let v : F := ⟨i, p, hp⟩
  exact good v ((Metric.mem_closedBall.mp hq).trans_lt ((half_lt_self hη).trans_le (lower v)))

end StandardProjection.SlicedProjection

end

end Turaev94.RibbonGraphs
