/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp

/-!
# Smooth cutoffs for compact isotopy tracks

The cutoff is constant on neighborhoods of two disjoint sets. Compact
support gives uniform control of all spatial derivatives of a short
increment of the motion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function Metric
open scoped Topology ContDiff

/-- Separate a compact moving track from a closed stationary set by a compactly supported
smooth function, locally one on the former and locally zero on the latter. -/
theorem exists_smooth_track_cutoff {K B : Set Space} (hK : IsCompact K) (hB : IsClosed B)
    (h : Disjoint K B) : ∃ ρ : Space → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x ∈ K, ρ =ᶠ[𝓝 x] fun _ ↦ 1) ∧ ∀ x ∈ B, ρ =ᶠ[𝓝 x] fun _ ↦ 0 := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
  let U := ball (0 : Space) R ∩ Bᶜ
  have incl : K ⊆ U := fun x hx ↦ ⟨hR hx,disjoint_left.mp h hx⟩
  obtain ⟨f,hf,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_ball.inter hB.isOpen_compl) hK.isClosed incl
  let ρ (x : Space) := (Real.smoothTransition (3*f x-1) : ℝ)
  have off {x : Space} (hx : x ∉ U) : f x = 0 := by
    by_contra hn
    apply hx
    change x ∈ ball 0 R ∩ Bᶜ
    rw [← hsupp]
    exact hn
  have zero (x : Space) (hx : f x = 0) : ρ =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have lt : f x < 1/3 := by rw [hx]; norm_num
    filter_upwards [hf.continuous.continuousAt.eventually_lt continuousAt_const lt] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith : 3*f y - 1 ≤ 0)
  refine ⟨ρ,by dsimp [ρ]; fun_prop, ?_, ?_, fun x hx ↦ zero x (off (fun hu ↦ hu.2 hx))⟩
  · apply (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport ρ)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hu : x ∉ U := fun hu ↦ hn (ball_subset_closedBall hu.1)
    exact hx ((zero x (off hu)).eq_of_nhds)
  · intro x hx
    have lt : 2/3 < f x := by rw [(hone x).mp hx]; norm_num
    filter_upwards [continuousAt_const.eventually_lt hf.continuous.continuousAt lt] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3*f y - 1)

namespace AmbientIsotopy

/-- The cutoff displacement from time `s` to time `t`. Subtracting the two forward images
at the same inverse point makes a zero increment identically zero on ambient space. -/
noncomputable def cutoffDisplacement (I : AmbientIsotopy) (ρ : Space → ℝ) (s t : ℝ) (x : Space) :
    Space := ρ x • (I.forward (t,I.backward (s,x)) - I.forward (s,I.backward (s,x)))

theorem smooth_cutoffDisplacement (I : AmbientIsotopy) {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Space ↦ I.cutoffDisplacement ρ p.1.1 p.1.2 p.2) := by
  let back (p : (ℝ × ℝ) × Space) := I.backward (p.1.1,p.2)
  have hb : ContDiff ℝ ∞ back := I.smooth_inv.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (hρ.comp contDiff_snd).smul ((I.smooth.comp (contDiff_fst.snd.prodMk hb)).sub
    (I.smooth.comp (contDiff_fst.fst.prodMk hb)))

/-- A common time step controls the derivative on all of space, including outside the slab. -/
theorem exists_cutoffDisplacement_bound (I : AmbientIsotopy) {ρ : Space → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist t s < δ →
      ∀ x, ‖fderiv ℝ (I.cutoffDisplacement ρ s t) x‖ ≤ 1/2 := by
  let D (p : (ℝ × ℝ) × Space) := I.cutoffDisplacement ρ p.1.1 p.1.2 p.2
  let A := (0 : Space →L[ℝ] (ℝ × ℝ)).prod (ContinuousLinearMap.id ℝ Space)
  let dD (p : (ℝ × ℝ) × Space) := (fderiv ℝ D p).comp A
  have hd := I.smooth_cutoffDisplacement hρ
  have he (s t : ℝ) (x : Space) : fderiv ℝ (I.cutoffDisplacement ρ s t) x = dD ((s,t),x) := by
    have ins : HasFDerivAt (fun y : Space ↦ ((s,t),y)) A x :=
      (hasFDerivAt_const (s,t) x).prodMk (hasFDerivAt_id x)
    exact ((hd.differentiable (by decide) ((s,t),x)).hasFDerivAt.comp x ins).fderiv
  have continuous : Continuous dD :=
    (hd.continuous_fderiv (by decide)).clm_comp continuous_const
  let time := Icc (0 : ℝ) 1
  have compact : IsCompact ((time ×ˢ time) ×ˢ tsupport ρ) := (isCompact_Icc.prod isCompact_Icc).prod hc
  obtain ⟨δ,hδ,control⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous continuous.continuousOn) (1/2) (by norm_num)
  refine ⟨δ,hδ,fun s hs t ht hst x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ρ
  · have hdist : dist ((s,t),x) ((s,s),x) < δ := by simpa [Prod.dist_eq] using hst
    have h := control ((s,t),x) (show ((s,t),x) ∈ (time ×ˢ time) ×ˢ tsupport ρ from ⟨⟨hs,ht⟩,hx⟩)
      ((s,s),x) (show ((s,s),x) ∈ (time ×ˢ time) ×ˢ tsupport ρ from ⟨⟨hs,hs⟩,hx⟩) hdist
    have diagonal : I.cutoffDisplacement ρ s s = fun _ ↦ 0 := by funext y; simp [cutoffDisplacement]
    rw [← he, ← he, diagonal, fderiv_const_apply, dist_zero_right] at h
    exact h.le
  · have eq : I.cutoffDisplacement ρ s t =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
      simp [cutoffDisplacement,hy]
    rw [eq.fderiv_eq, fderiv_const_apply, norm_zero]
    norm_num

end AmbientIsotopy

end Turaev94.RibbonGraphs

