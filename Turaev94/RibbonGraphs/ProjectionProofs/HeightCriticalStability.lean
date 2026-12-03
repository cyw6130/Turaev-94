/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.EventHeightIsotopy
public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Critical points under localized height displacements

A height displacement that is locally constant at every critical point preserves
the critical set for all sufficiently small amplitudes. At a critical point it is
a translation of the height germ, so its minimum or maximum type and its second
derivative are preserved as well. Compactness supplies one amplitude bound for
all strands, including the seam of a periodic annulus.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

/-- Height of a core after the planar vertical displacement. -/
noncomputable def shiftedCoreHeight (f : (ℝ × ℝ) → ℝ) (a : ℝ) (r : G.Strand) (u : ℝ) : ℝ :=
  (pictureHeightShift f a (G.projectedCore r u)).2

private theorem shifted_critical_stability {h b : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hb : ContDiff ℝ ∞ b)
    (flat : ∀ u ∈ Icc (0 : ℝ) 1, deriv h u = 0 → ∃ c, b =ᶠ[𝓝 u] fun _ ↦ c) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      deriv (fun v ↦ h v + a * b v) u = 0 ↔ deriv h u = 0 := by
  have diff (a u : ℝ) : deriv (fun v ↦ h v + a * b v) u = deriv h u + a * deriv b u :=
    ((hh.differentiable (by decide) u).hasDerivAt.add
      ((hb.differentiable (by decide) u).hasDerivAt.const_mul a)).deriv
  simp only [diff]
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  by_cases hc : deriv h u = 0
  · obtain ⟨c,eq⟩ := flat u hu hc
    have dz : deriv b =ᶠ[𝓝 u] fun _ ↦ 0 := eq.deriv.trans (by simp)
    filter_upwards [continuousAt_snd.eventually dz] with p hp
    simp only [hp,mul_zero,add_zero]
  · have dh := (contDiff_infty_iff_deriv.mp hh).2.continuous
    have db := (contDiff_infty_iff_deriv.mp hb).2.continuous
    have cont : Continuous (fun p : ℝ × ℝ ↦ deriv h p.2 + p.1 * deriv b p.2) :=
      (dh.comp continuous_snd).add (continuous_fst.mul (db.comp continuous_snd))
    filter_upwards [cont.continuousAt.eventually_ne (by simpa using hc),
      (dh.comp continuous_snd).continuousAt.eventually_ne hc] with p hn ho
    exact iff_of_false hn ho

/-- A smooth profile locally constant near the projected critical points has one
amplitude neighborhood where it introduces or removes no critical parameters. -/
theorem eventually_shiftedCoreHeight_critical_iff {f : (ℝ × ℝ) → ℝ} (smooth : ContDiff ℝ ∞ f)
    (flat : ∀ p : G.CorePoint, (G.tangent p).2 = 0 → ∃ c, f =ᶠ[𝓝 (G.location p)] fun _ ↦ c) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p : G.CorePoint,
      deriv (G.shiftedCoreHeight f a p.1) p.2.val = 0 ↔ (G.tangent p).2 = 0 := by
  have strand (r : G.Strand) := shifted_critical_stability
    (G.contDiff_projectedCore r).snd (smooth.comp (G.contDiff_projectedCore r))
    (fun u hu hc ↦ by
      let adm := G.admissibleParameter_of_mem_Icc r hu
      let p := G.corePointAt r u adm
      have vel : (G.tangent p).2 = 0 := by
        rw [G.tangent_corePointAt]
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
          ((G.contDiff_projectedCore r).differentiable (by decide) u).hasDerivAt).deriv.symm.trans hc
      obtain ⟨c,hc⟩ := flat p vel
      rw [G.location_corePointAt] at hc
      exact ⟨c,(G.contDiff_projectedCore r).continuous.continuousAt.eventually hc⟩)
  filter_upwards [eventually_all.mpr strand] with a ha p
  rw [← G.deriv_heightFunction]
  exact ha p.1 p.2.val (G.coreParam_mem_Icc p)

/-- Where the displacement is constant the shifted height germ differs by an additive
constant, preserving its extrema and second derivative at any amplitude. -/
theorem shiftedCoreHeight_extrema_of_locally_constant {f : (ℝ × ℝ) → ℝ} (a : ℝ)
    (p : G.CorePoint) {c : ℝ} (flat : f =ᶠ[𝓝 (G.location p)] fun _ ↦ c) :
    (IsLocalMin (G.shiftedCoreHeight f a p.1) p.2.val ↔ IsLocalMin (G.heightFunction p.1) p.2.val) ∧
    (IsLocalMax (G.shiftedCoreHeight f a p.1) p.2.val ↔ IsLocalMax (G.heightFunction p.1) p.2.val) ∧
    deriv (deriv (G.shiftedCoreHeight f a p.1)) p.2.val = deriv (deriv (G.heightFunction p.1)) p.2.val := by
  let h := G.heightFunction p.1
  have eq : G.shiftedCoreHeight f a p.1 =ᶠ[𝓝 p.2.val] fun u ↦ h u + a*c := by
    filter_upwards [(G.contDiff_projectedCore p.1).continuous.continuousAt.eventually flat] with u hu
    exact congrArg (fun v ↦ h u + a*v) hu
  rw [eq.isLocalMin_iff,eq.isLocalMax_iff,eq.deriv.deriv_eq]
  refine ⟨?_,?_,?_⟩
  · simp only [IsLocalMin,IsMinFilter,add_le_add_iff_right,h]
  · simp only [IsLocalMax,IsMaxFilter,add_le_add_iff_right,h]
  · have d : deriv (fun u ↦ h u + a*c) = deriv h := funext fun u ↦ deriv_add_const _
    rw [d]

end Turaev94.RibbonGraphs.RibbonSurface
