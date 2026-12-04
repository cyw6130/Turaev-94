/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.FramingAngle
public import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardStability

/-!
# A derivative tolerance for blackboard framing

The positive picture Jacobian of a blackboard patch persists on its whole
compact parameter square when the ambient differential is close to the
identity. One tolerance applies to every material ribbon of a standard projection.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology ContDiff

private theorem eventually_positive_differential {P : SmoothPatch} (black : P.IsBlackboard) :
    ∀ᶠ A : Space →L[ℝ] Space in 𝓝 (ContinuousLinearMap.id ℝ Space), ∀ x ∈ unitSquare,
      0 < pictureArea (picture (A (fderiv ℝ P.param x (1,0))))
        (picture (A (fderiv ℝ P.param x (0,1)))) := by
  let f (A : Space →L[ℝ] Space) := A ∘ P.param
  have smooth : ContDiff ℝ ∞ (Function.uncurry f) :=
    contDiff_fst.clm_apply (P.smooth.comp contDiff_snd)
  filter_upwards [black.eventually_pos smooth (a := ContinuousLinearMap.id ℝ Space) rfl] with A pos
  intro x hx
  have h := pos x hx
  change 0 < projectedJacobian (A ∘ P.param) x at h
  rwa [projectedJacobian,fderiv_comp x A.differentiableAt (P.smooth.differentiable (by decide) _),
    A.fderiv] at h

/-- For a blackboard starting surface, a sufficiently small differential on the
actual support preserves the sign everywhere, including on annular seams. -/
theorem StandardProjection.exists_blackboard_tolerance {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] {s t : List (SignedColor C)}
    {G : ColoredRibbonSurface C s t} (D : StandardProjection G) :
    ∃ ε > (0:ℝ), ∀ (f : Space → Space), Differentiable ℝ f →
      (∀ p ∈ G.surface.support, ‖fderiv ℝ f p - ContinuousLinearMap.id ℝ Space‖ < ε) →
      ∀ i : G.surface.Strand, ∀ x ∈ unitSquare,
        0 < projectedJacobian (f ∘ (G.surface.strandPatch i).param) x := by
  have black (i : G.surface.Strand) : (G.surface.strandPatch i).IsBlackboard := by
    cases i with
    | inl b => exact D.band_blackboard b
    | inr a => exact D.annulus_blackboard a
  obtain ⟨ε,hε,near⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr fun i ↦
    eventually_positive_differential (black i))
  refine ⟨ε,hε,?_⟩
  intro f hf small i x hx
  let P := G.surface.strandPatch i
  have mem : P.param x ∈ G.surface.support := by
    cases i with
    | inl b => exact .inl (.inl (mem_iUnion.mpr ⟨b,x,hx,rfl⟩))
    | inr a => exact .inl (.inr (mem_iUnion.mpr ⟨a,x,hx,rfl⟩))
  have close : fderiv ℝ f (P.param x) ∈ Metric.ball (ContinuousLinearMap.id ℝ Space) ε := by
    simpa only [Metric.mem_ball,dist_eq_norm] using small _ mem
  rw [projectedJacobian,fderiv_comp x (hf _) (P.smooth.differentiable (by decide) _)]
  exact near close i x hx

/-- At any blackboard material sample there is an open time window on which
the moving Jacobians stay positive on all full patch squares. -/
theorem StandardProjection.exists_positive_jacobian_window {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] {s t : List (SignedColor C)}
    (G : ColoredRibbonSurface C s t) (I : AmbientIsotopy) (a : unitInterval)
    (hc : (I.atTime a.val a.property).Collared)
    (D : StandardProjection ((I.atTime a.val a.property).mapColoredSurface G hc)) :
    ∃ δ > (0 : ℝ), ∀ t : ℝ, dist t a.val < δ → ∀ i : G.surface.Strand, ∀ x ∈ unitSquare,
      0 < projectedJacobian (I.timeMap t ∘ (G.surface.strandPatch i).param) x := by
  let J := I.atTime a.val a.property
  let M := J.mapColoredSurface G hc
  have black (i : G.surface.Strand) : (M.surface.strandPatch i).IsBlackboard := by
    cases i with
    | inl b => exact D.band_blackboard b
    | inr j => exact D.annulus_blackboard j
  have ep : I.timeMap a.val = J.endpoint := funext fun p ↦ (I.atTime_endpoint _ _ p).symm
  have window (i : G.surface.Strand) : ∀ᶠ t in 𝓝 a.val, ∀ x ∈ unitSquare,
      0 < projectedJacobian (I.timeMap t ∘ (G.surface.strandPatch i).param) x := by
    apply (black i).eventually_pos (f := fun t ↦ I.timeMap t ∘ (G.surface.strandPatch i).param)
      (I.smooth.comp (contDiff_fst.prodMk ((G.surface.strandPatch i).smooth.comp contDiff_snd)))
    rw [ep]
    cases i <;> rfl
  obtain ⟨δ,pos,near⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr window)
  exact ⟨δ,pos,fun _ ht ↦ near (Metric.mem_ball.mpr ht)⟩

end Turaev94.RibbonGraphs
