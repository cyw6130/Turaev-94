/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainInverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Inversion of a smoothly varying interval parameter

Each strictly increasing fiber map fixing zero and one is bijective on the
closed interval. Its inverse is jointly smooth along the square, with strictly
positive fiber derivative at the two endpoints as well as in the interior.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

/-- Invert a smooth family of regular reparametrizations of the closed unit interval. -/
theorem exists_smooth_interval_family_inverse {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ x ∈ Icc (0:ℝ) 1, f (x,0) = 0)
    (h₁ : ∀ x ∈ Icc (0:ℝ) 1, f (x,1) = 1)
    (pos : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, 0 < deriv (fun t ↦ f (x,t)) z) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ Icc (0:ℝ) 1,
      BijOn (fun t ↦ g (x,t)) (Icc 0 1) (Icc 0 1) ∧
      LeftInvOn (fun t ↦ g (x,t)) (fun t ↦ f (x,t)) (Icc 0 1) ∧
      RightInvOn (fun t ↦ g (x,t)) (fun t ↦ f (x,t)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, 0 < deriv (fun z ↦ g (x,z)) t := by
  let F (p : ℝ × ℝ) := (p.1,f p)
  have smooth : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf
  have mono (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : StrictMonoOn (fun t ↦ f (x,t)) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..)
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun z hz ↦ pos x hx z (interior_subset hz))
  have image (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      (fun t ↦ f (x,t)) '' Icc 0 1 = Icc 0 1 := by
    rw [ContinuousOn.image_Icc_of_monotoneOn (f := fun t ↦ f (x,t)) zero_le_one
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn (mono x hx).monotoneOn]
    rw [h₀ x hx,h₁ x hx]
  have inj : InjOn F unitSquare := by
    rintro ⟨x,t⟩ hx ⟨y,z⟩ hy he
    obtain ⟨rfl,he'⟩ := Prod.mk.inj he
    exact Prod.ext rfl ((mono x hx.1).injOn hx.2 hy.2 he')
  have deriv_fiber (x t : ℝ) : deriv (fun z ↦ f (x,z)) t = fderiv ℝ f (x,t) (0,1) :=
    ((hf.differentiable (by decide) (x,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  have rank (p : ℝ × ℝ) (hp : p ∈ unitSquare) : Injective (fderiv ℝ F p) := by
    let D := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ f p)
    have hd : HasFDerivAt F D p := hasFDerivAt_fst.prodMk (hf.differentiable (by decide) p).hasFDerivAt
    rw [hd.fderiv]
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨x,z⟩ he
    have hx : x = 0 := congrArg Prod.fst he
    subst x
    have hz : fderiv ℝ f p (0,z) = 0 := congrArg Prod.snd he
    rw [show ((0,z) : ℝ × ℝ) = z • (0,1) by simp,map_smul,← deriv_fiber p.1 p.2] at hz
    exact Prod.ext rfl (eq_zero_of_ne_zero_of_mul_right_eq_zero (pos _ hp.1 _ hp.2).ne' hz)
  obtain ⟨G,hG,hinv⟩ := exists_smooth_square_inverse smooth inj rank
  let g (p : ℝ × ℝ) := (G p).2
  have hg : ContDiff ℝ ∞ g := hG.snd
  refine ⟨g,hg,fun x hx ↦ ?_⟩
  have left : LeftInvOn (fun z ↦ g (x,z)) (fun t ↦ f (x,t)) (Icc 0 1) :=
    fun t ht ↦ congrArg Prod.snd ((hinv (x,t) ⟨hx,ht⟩).eq_of_nhds)
  have onto : SurjOn (fun t ↦ f (x,t)) (Icc 0 1) (Icc 0 1) := (image x hx).ge
  have into : MapsTo (fun t ↦ f (x,t)) (Icc 0 1) (Icc 0 1) := (image_subset_iff.mp (image x hx).le)
  have right : RightInvOn (fun z ↦ g (x,z)) (fun t ↦ f (x,t)) (Icc 0 1) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := onto hy
    rw [left hz]
  refine ⟨⟨?_,right.injOn,?_⟩,left,right,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := onto hy
    rwa [left hz]
  · intro y hy
    exact ⟨_,into hy,left hy⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := onto hy
    have zz := (hinv (x,z) ⟨hx,hz⟩).comp_tendsto
      ((continuous_const.prodMk continuous_id : Continuous fun t : ℝ ↦ (x,t)).continuousAt)
    have eq : (fun t ↦ g (x,f (x,t))) =ᶠ[𝓝 z] id := zz.mono fun _ he ↦ congrArg Prod.snd he
    have ds (b : ℝ × ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (t : ℝ) :
        DifferentiableAt ℝ (fun u ↦ b (x,u)) t :=
      ((hb.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)) t
    have dcomp := ((ds g hg _).hasDerivAt.comp z (ds f hf z).hasDerivAt).deriv
    change deriv (fun t ↦ g (x,f (x,t))) z = _ at dcomp
    rw [eq.deriv_eq,deriv_id] at dcomp
    exact (mul_pos_iff_of_pos_right (pos x hx z hz)).mp (dcomp ▸ zero_lt_one)

end Turaev94.RibbonGraphs
