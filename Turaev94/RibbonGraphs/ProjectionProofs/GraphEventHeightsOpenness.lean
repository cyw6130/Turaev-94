/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsMorse
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters

/-!
# Openness of the interior Morse condition on ribbon cores

A compact parameter interval gives a single amplitude bound for a smooth
perturbation of its height. An open set of permitted critical parameters
excludes the band endpoints. Periodicity includes both lifts of each angular seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Filter Set Function
open scoped Topology ContDiff

private theorem eventually_morse_add {f b : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    {U : Set ℝ} (op : IsOpen U) (good : ∀ u ∈ Icc (0 : ℝ) 1,
      deriv f u = 0 → u ∈ U ∧ deriv (deriv f) u ≠ 0) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, deriv (fun v ↦ f v + a*b v) u = 0 →
      u ∈ U ∧ deriv (deriv (fun v ↦ f v + a*b v)) u ≠ 0 := by
  have d (f b : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (a : ℝ) :
      deriv (fun v ↦ f v + a*b v) = fun v ↦ deriv f v + a*deriv b v := funext fun u ↦
    ((hf.differentiable (by decide) u).hasDerivAt.add ((hb.differentiable (by decide) u).hasDerivAt.const_mul a)).deriv
  have df := (contDiff_infty_iff_deriv.mp hf).2
  have db := (contDiff_infty_iff_deriv.mp hb).2
  have near {h k : ℝ → ℝ} (ch : Continuous h) (ck : Continuous k) {u : ℝ} (hn : h u ≠ 0) :
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,u), h p.2 + p.1*k p.2 ≠ 0 := by
    have ct := (ch.comp continuous_snd).add (continuous_fst.mul (ck.comp continuous_snd))
    exact ct.continuousAt.eventually_ne (by simpa using hn)
  simp only [d f b hf hb,d (deriv f) (deriv b) df db]
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  by_cases hz : deriv f u = 0
  · obtain ⟨hi,hn⟩ := good u hu hz
    filter_upwards [continuousAt_snd.eventually (op.mem_nhds hi),
      near (contDiff_infty_iff_deriv.mp df).2.continuous (contDiff_infty_iff_deriv.mp db).2.continuous hn]
      with p hp hd
    exact fun _ ↦ ⟨hp,hd⟩
  · filter_upwards [near df.continuous db.continuous hz] with p hp
    exact fun h ↦ (hp h).elim

/-- Sufficiently small amplitudes of a smooth perturbation of the core
heights preserve interior nondegeneracy simultaneously on all strands. -/
theorem eventually_interior_morse_height_add {k l : ℕ} (P : RibbonSurface k l)
    (morse : ∀ p : P.CorePoint, (P.tangent p).2 = 0 →
      P.InteriorParameter p ∧ deriv (deriv (P.heightFunction p.1)) p.2.val ≠ 0)
    (b : P.Strand → ℝ → ℝ) (smooth : ∀ r, ContDiff ℝ ∞ (b r)) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p : P.CorePoint,
      let h := fun v ↦ P.heightFunction p.1 v + a*b p.1 v
      deriv h p.2.val = 0 → P.InteriorParameter p ∧ deriv (deriv h) p.2.val ≠ 0 := by
  let U : P.Strand → Set ℝ := Sum.elim (fun _ ↦ Ioo 0 1) (fun _ ↦ univ)
  have good (r : P.Strand) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hz : deriv (P.heightFunction r) u = 0) :
      u ∈ U r ∧ deriv (deriv (P.heightFunction r)) u ≠ 0 := by
    have crit (p : P.CorePoint) (h : deriv (P.heightFunction p.1) p.2.val = 0) :=
      morse p ((P.deriv_heightFunction p).symm.trans h)
    cases r with
    | inl i => exact crit ⟨.inl i,u,hu⟩ hz
    | inr j =>
      refine ⟨mem_univ _,?_⟩
      rcases hu.2.lt_or_eq with h | rfl
      · exact (crit ⟨.inr j,u,hu.1,h⟩ hz).2
      · have hd := periodic_height_deriv (P.periodic_heightFunction j)
        have h₁ := hd 0
        have h₂ := periodic_height_deriv hd 0
        rw [zero_add] at h₁ h₂
        rw [h₂]
        exact (crit ⟨.inr j,0,le_rfl,zero_lt_one⟩ (h₁.symm.trans hz)).2
  have op (r : P.Strand) : IsOpen (U r) := by cases r <;> first | exact isOpen_Ioo | exact isOpen_univ
  have all := eventually_all.mpr fun r ↦ eventually_morse_add (f := P.heightFunction r)
    (P.contDiff_projectedCore r).snd (smooth r) (op r) (good r)
  filter_upwards [all] with a ha p
  obtain ⟨b | j,u⟩ := p
  · exact ha (.inl b) u.val (P.coreParam_mem_Icc ⟨.inl b,u⟩)
  · exact ha (.inr j) u.val (P.coreParam_mem_Icc ⟨.inr j,u⟩)

end Turaev94.RibbonGraphs.RibbonSurface
