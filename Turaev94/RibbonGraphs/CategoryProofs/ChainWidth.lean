/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainInterval
import Turaev94.RibbonGraphs.CategoryProofs.ChainFiber
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Extending the width parameter over a strip

After straightening height, each short horizontal slice is parametrized by an
increasing map onto the full width interval. Interpolate those maps with the
identity in the longitudinal coordinate, then invert on each width fiber.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

/-- Extend the inverse of a regular width parametrization on a collar to the
entire strip, keeping the other end fixed. The first argument of `w` is the
longitudinal coordinate. -/
theorem exists_transverse_reparam {w : ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ w) {d : ℝ}
    (hd : 0 < d) (cover : ∀ t ∈ Icc (0:ℝ) d, (fun x ↦ w (t,x)) '' Icc 0 1 = Icc 0 1)
    (pos : ∀ t ∈ Icc (0:ℝ) d, ∀ x ∈ Icc (0:ℝ) 1, 0 < deriv (fun u ↦ w (t,u)) x) :
    ∃ (g : IntervalReparam) (δ : ℝ), 0 < δ ∧
      (∀ t ∈ Icc (0:ℝ) δ, ∀ x ∈ Icc (0:ℝ) 1, w (t,g.toFun (t,x)) = x) ∧
      ∀ t ∈ Icc (1/2:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, g.toFun (t,x) = x := by
  let δ := min (d/3) (1/8)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have δd : δ ≤ d/3 := min_le_left ..
  have δ₁ : δ ≤ 1/8 := min_le_right ..
  let b (t : ℝ) := Real.smoothTransition ((t-δ)/δ)
  have bs : ContDiff ℝ ∞ b := by dsimp [b]; fun_prop
  have lo (t : ℝ) (ht : t ≤ δ) : b t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)
  have hi (t : ℝ) (ht : 2*δ ≤ t) : b t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))
  let f (p : ℝ × ℝ) := (1-b p.1)*w p+b p.1*p.2
  have fs : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have endpt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f (t,0) = 0 ∧ f (t,1) = 1 := by
    by_cases h : 2*δ ≤ t
    · simp [f,hi t h]
    have hc : t ∈ Icc (0:ℝ) d := ⟨ht.1,by linarith⟩
    have mono := strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1)
      (f := fun x ↦ w (t,x)) (hs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun x hx ↦ pos t hc x (interior_subset hx))
    let along : IntervalReparam := {
      toFun := fun p ↦ w (t,p.2)
      smooth := hs.comp (contDiff_const.prodMk contDiff_snd)
      bijective := fun _ _ ↦ ⟨image_subset_iff.mp (cover t hc).le,mono.injOn,(cover t hc).ge⟩
      positive := fun _ _ ↦ pos t hc }
    have h₀ : w (t,0) = 0 := along.at_zero 0 ⟨le_rfl,zero_le_one⟩
    have h₁ : w (t,1) = 1 := along.at_one 0 ⟨le_rfl,zero_le_one⟩
    simp [f,h₀,h₁]
  have speed (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      0 < deriv (fun u ↦ f (t,u)) x := by
    by_cases ht' : 2*δ ≤ t
    · simp [f,hi t ht']
    have hw : DifferentiableAt ℝ (fun u ↦ w (t,u)) x :=
      ((hs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)) x
    have he := (hw.hasDerivAt.const_mul (1-b t)).add ((hasDerivAt_id x).const_mul (b t))
    rw [show deriv (fun u ↦ f (t,u)) x = _ from he.deriv]
    have hp := pos t (show t ∈ Icc (0:ℝ) d from ⟨ht.1,by linarith⟩) x hx
    have hlo : 0 ≤ b t := Real.smoothTransition.nonneg _
    have hhi : b t ≤ 1 := Real.smoothTransition.le_one _
    rcases hlo.eq_or_lt with he|he
    · rw [← he]; simpa using hp
    · linarith [mul_nonneg (sub_nonneg.mpr hhi) hp.le]
  obtain ⟨g,hg,inv⟩ := exists_smooth_interval_family_inverse fs (fun x hx ↦ (endpt x hx).1)
    (fun x hx ↦ (endpt x hx).2) speed
  let G : IntervalReparam := ⟨g,hg,fun x hx ↦ (inv x hx).1,fun x hx ↦ (inv x hx).2.2.2⟩
  refine ⟨G,δ,hδ,?_,?_⟩
  · intro t ht x hx
    have ht₁ : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
    have h := (inv t ht₁).2.2.1 hx
    simpa [G,f,lo t ht.2] using h
  · intro t ht x hx
    have ht₁ : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
    have h := (inv t ht₁).2.1 hx
    simpa [G,f,hi t (by linarith [ht.1])] using h

end Turaev94.RibbonGraphs
