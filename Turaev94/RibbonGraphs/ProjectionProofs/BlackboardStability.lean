/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsCharts
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Stability of blackboard framing

The signed picture area is the oriented volume against the negative depth vector.
Compactness makes its strict positivity uniform on each closed parameter square.
The same argument gives a strip of uniform width around a positively framed core.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped ContDiff Topology

theorem pictureArea_eq_orientedVolume (a b : Space) :
    pictureArea (picture a) (picture b) = orientedVolume a b (0,-1,0) := by
  simp [pictureArea, picture, orientedVolume]
  ring

theorem SmoothPatch.isBlackboard_iff_positivelyOriented (P : SmoothPatch) :
    P.IsBlackboard ↔ P.positivelyOriented (fun _ ↦ (0,-1,0)) := by
  simp only [IsBlackboard, positivelyOriented, pictureArea_eq_orientedVolume]

/-- In the right-handed ambient coordinates the positive chart normal points toward
negative depth everywhere on a blackboard patch. -/
theorem SmoothPatch.IsBlackboard.cross_depth_neg {P : SmoothPatch} (hb : P.IsBlackboard)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (Space.cross (fderiv ℝ P.param p (1,0)) (fderiv ℝ P.param p (0,1))).2.1 < 0 := by
  have h := hb p hp
  dsimp only [Space.cross]
  dsimp only [pictureArea, picture] at h
  linarith only [h]

/-- Projected Jacobian of a smooth parametrization of a rectangular piece. -/
noncomputable def projectedJacobian (f : ℝ × ℝ → Space) (p : ℝ × ℝ) : ℝ :=
  pictureArea (picture (fderiv ℝ f p (1,0))) (picture (fderiv ℝ f p (0,1)))

/-- Joint continuity also controls a family of varying charts, including at its corners. -/
theorem continuous_projectedJacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ × ℝ → Space} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    Continuous (fun p : E × (ℝ × ℝ) ↦ projectedJacobian (f p.1) p.2) := by
  have partialDeriv (v : ℝ × ℝ) : Continuous (fun p : E × (ℝ × ℝ) ↦ fderiv ℝ (f p.1) p.2 v) := by
    have joint : ContDiff ℝ ∞ (Function.uncurry (fun p : E × (ℝ × ℝ) ↦ f p.1)) :=
      hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (joint.fderiv_apply (n := 0) contDiff_snd contDiff_const (by decide)).continuous
  exact ((partialDeriv (1,0)).fst.mul (partialDeriv (0,1)).snd.snd).sub
    ((partialDeriv (1,0)).snd.snd.mul (partialDeriv (0,1)).fst)

/-- Small smooth perturbations of a blackboard patch retain its framing on the whole square. -/
theorem SmoothPatch.IsBlackboard.eventually_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : SmoothPatch} (h : P.IsBlackboard) {f : E → ℝ × ℝ → Space}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) {a : E} (ha : f a = P.param) :
    ∀ᶠ b in 𝓝 a, ∀ p ∈ unitSquare, 0 < projectedJacobian (f b) p := by
  apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
  intro p hp
  exact (continuous_projectedJacobian hf).continuousAt.eventually
    (lt_mem_nhds (show 0 < projectedJacobian (f a) p from ha ▸ h p hp))

/-- If the orientation is blackboard along a band core, a uniformly wide strip around it
still has positive projected Jacobian. -/
theorem SmoothPatch.eventually_band_jacobian_pos (P : SmoothPatch) {u : ℝ}
    (h : ∀ v ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian P.param (u,v)) :
    ∀ᶠ x in 𝓝 u, ∀ v ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian P.param (x,v) := by
  have hc := continuous_projectedJacobian (f := fun _ : ℝ ↦ P.param)
  have cont : Continuous (projectedJacobian P.param) :=
    (hc (P.smooth.comp contDiff_snd)).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun y hy ↦
    cont.continuousAt.eventually (lt_mem_nhds (h y hy))

/-- Uniform width in the radial coordinate of an annulus, including the angular seam. -/
theorem SmoothPatch.eventually_annulus_jacobian_pos (P : SmoothPatch) {v : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian P.param (u,v)) :
    ∀ᶠ y in 𝓝 v, ∀ u ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian P.param (u,y) := by
  have hc := continuous_projectedJacobian (f := fun _ : ℝ ↦ P.param)
  have cont : Continuous (fun p : ℝ × ℝ ↦ projectedJacobian P.param (p.2,p.1)) :=
    (hc (P.smooth.comp contDiff_snd)).comp
      ((continuous_const (y := (0 : ℝ))).prodMk (continuous_snd.prodMk continuous_fst))
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun x hx ↦
    cont.continuousAt.eventually (lt_mem_nhds (h x hx))

end Turaev94.RibbonGraphs
