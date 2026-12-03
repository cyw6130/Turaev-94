/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth changes of parameters on a closed square

A regular change of parameters that is injective on the square has a single
smooth inverse along its entire image. Cutting that inverse off inside its open
domain supplies the global smooth extension required for a ribbon patch.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

/-- A smooth map regular and injective on the parameter square admits a globally
smooth left inverse there. In fact their composite is locally the identity at
each point of the square, so the inverse transports the full derivative at corners. -/
theorem exists_smooth_square_inverse {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hi : InjOn f unitSquare) (hd : ∀ x ∈ unitSquare, Injective (fderiv ℝ f x)) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ unitSquare, g ∘ f =ᶠ[𝓝 x] id := by
  let K := unitSquare
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let R := {x | (fderiv ℝ f x).IsInvertible}
  have hR : IsOpen R :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (hf.continuous_fderiv (by decide))
  have hKR : K ⊆ R := by
    intro x hx
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap
      (hd x hx)).toContinuousLinearEquiv,rfl⟩
  have localInj (p : ℝ × ℝ) (hp : p ∈ R) : ∃ u ∈ 𝓝 p, InjOn f u := by
    obtain ⟨D,hD⟩ := hp
    have deriv : HasFDerivAt f D.toContinuousLinearMap p :=
      hD.symm ▸ (hf.differentiable (by decide) p).hasFDerivAt
    let E := hf.contDiffAt.toOpenPartialHomeomorph f deriv (by decide)
    exact ⟨E.source,E.open_source.mem_nhds
      (hf.contDiffAt.mem_toOpenPartialHomeomorph_source deriv _),E.injOn⟩
  obtain ⟨W,hW,hKW,hWi⟩ := hi.exists_isOpen_superset hK
    (fun _ _ ↦ hf.continuous.continuousAt) fun p hp ↦ localInj p (hKR hp)
  let U := W ∩ R
  have hU : IsOpen U := hW.inter hR
  have hKU : K ⊆ U := subset_inter hKW hKR
  let V := f '' U
  let g := invFunOn f U
  have left : LeftInvOn g f U := (hWi.mono inter_subset_left).leftInvOn_invFunOn
  have localData (p : ℝ × ℝ) (hp : p ∈ U) : V ∈ 𝓝 (f p) ∧ ContDiffAt ℝ ∞ g (f p) := by
    obtain ⟨D,hD⟩ := hp.2
    have deriv : HasFDerivAt f D.toContinuousLinearMap p :=
      hD.symm ▸ (hf.differentiable (by decide) p).hasFDerivAt
    have strict := hf.contDiffAt.hasStrictFDerivAt deriv (by decide)
    constructor
    · rw [← strict.map_nhds_eq_of_equiv]
      change f ⁻¹' V ∈ 𝓝 p
      exact mem_of_superset (hU.mem_nhds hp) (subset_preimage_image f U)
    · apply (hf.contDiffAt.to_localInverse deriv (by decide)).congr_of_eventuallyEq
      apply strict.localInverse_unique
      filter_upwards [hU.mem_nhds hp] with q hq using left hq
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ ⟨p,hp,he⟩ ↦ he ▸ (localData p hp).1
  have hKV : f '' K ⊆ V := image_mono hKU
  obtain ⟨b,hb,_,support,one⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hV (hK.image hf.continuous).isClosed hKV
  let c (y : ℝ × ℝ) := Real.smoothTransition (3*b y-1)
  have hc : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul hb).sub contDiff_const)
  refine ⟨fun y ↦ c y • g y,contDiff_iff_contDiffAt.mpr (fun y ↦ ?_),fun x hx ↦ ?_⟩
  · by_cases hy : y ∈ V
    · obtain ⟨p,hp,rfl⟩ := hy
      exact hc.contDiffAt.smul (localData p hp).2
    · have bz : b y = 0 := notMem_support.mp (support ▸ hy)
      have near : ∀ᶠ q in 𝓝 y, b q < 1/3 :=
        hb.continuous.continuousAt.eventually_lt continuousAt_const (by rw [bz]; norm_num)
      apply (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq
      filter_upwards [near] with q hq
      rw [show c q = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),zero_smul]
  · have b₁ := (one (f x)).mp (mem_image_of_mem f hx)
    have near : ∀ᶠ q in 𝓝 x, (2/3 : ℝ) < b (f q) :=
      continuousAt_const.eventually_lt (hb.continuous.comp hf.continuous).continuousAt
        (by rw [b₁]; norm_num)
    filter_upwards [near,hU.mem_nhds (hKU hx)] with q hq hu
    change c (f q) • g (f q) = q
    rw [show c (f q) = 1 from Real.smoothTransition.one_of_one_le (by linarith),one_smul,left hu]

end Turaev94.RibbonGraphs
