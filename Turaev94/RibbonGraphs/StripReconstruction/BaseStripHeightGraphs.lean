/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.BaseStripHeightCollars
public import Turaev94.RibbonGraphs.StripReconstruction.WidthContraction
import Turaev94.RibbonGraphs.CategoryProofs.ChainInverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Full-width graphs over physical height

Once height is independent of width at the ends, a single narrowing makes
height regular on every longitudinal fiber. The inverse in material width
and physical height extends smoothly off the entire parameter square.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function Filter
open scoped ContDiff Topology

private theorem fiber_deriv (h : ℝ × ℝ → ℝ) (s : ContDiff ℝ ∞ h) (w t : ℝ) :
    deriv (fun v ↦ h (w,v)) t = fderiv ℝ h (w,t) (0,1) :=
  ((s.differentiable (by decide) (w,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t w).prodMk (hasDerivAt_id t))).deriv

/-- Regular core height extends to all width fibers after a common taper.
On the end margins the taper can vary because height there is constant in width. -/
theorem exists_widthContraction_regular_height {ι : Type*} [Fintype ι] (h : ι → ℝ × ℝ → ℝ)
    (sm : ∀ i, ContDiff ℝ ∞ (h i))
    (core : ∀ i t, t ∈ Icc (0:ℝ) 1 → deriv (fun v ↦ h i (1/2,v)) t ≠ 0)
    {δ : ℝ} (pos : 0 < δ)
    (ends : ∀ i p, p ∈ unitSquare → p.2 ≤ δ ∨ 1-δ ≤ p.2 → h i p = h i (1/2,p.2)) :
    ∃ W : WidthContraction, ∀ i p, p ∈ unitSquare →
      deriv (fun v ↦ h i (W.bandMap 1 (p.1,v))) p.2 ≠ 0 := by
  let A (r : ℝ) (p : ℝ × ℝ) := (1/2+r*(p.1-1/2),p.2)
  have ev (i) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ unitSquare, fderiv ℝ (h i) (A r p) (0,1) ≠ 0 := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro p hp
    have sA : Continuous (uncurry A) := by unfold A uncurry; fun_prop
    have cont := (((sm i).continuous_fderiv (by decide)).clm_apply (continuous_const (y := ((0,1) : ℝ × ℝ)))).comp sA
    apply (isOpen_ne_fun cont continuous_const).mem_nhds
    simpa [A,uncurry,← fiber_deriv _ (sm i)] using core i p.2 hp.2
  have near := eventually_all.mpr ev
  obtain ⟨r,⟨good,hr⟩,small⟩ := (((near.filter_mono (nhdsWithin_le_nhds :
    𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).and
      ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).exists
  let W : WidthContraction := ⟨r,hr,small.le,δ/2,half_pos pos⟩
  refine ⟨W,fun i p hp ↦ ?_⟩
  have mom : ContDiff ℝ ∞ (W.bandMap 1) := W.smooth_bandMap.comp (contDiff_const.prodMk contDiff_id)
  let f (z : ℝ) := h i (W.bandMap 1 (p.1,z))
  have sf : Differentiable ℝ f := (((sm i).comp mom).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
  by_cases edge : p.2 < δ ∨ 1-δ < p.2
  · have around : ∀ᶠ z in 𝓝 p.2, z < δ ∨ 1-δ < z := (isOpen_Iio.union isOpen_Ioi).mem_nhds edge
    have equal : f =ᶠ[𝓝[Icc 0 1] p.2] fun z ↦ h i (1/2,z) := by
      filter_upwards [around.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hI
      exact ends i _ (W.bandMap_mem 1 ⟨hp.1,hI⟩) (hz.imp le_of_lt le_of_lt)
    have eq := equal.derivWithin_eq_of_mem hp.2
    have sc : Differentiable ℝ (fun z ↦ h i (1/2,z)) := ((sm i).comp (contDiff_const.prodMk (contDiff_id (E := ℝ)))).differentiable (by decide)
    change deriv f p.2 ≠ 0
    rw [(sf _).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one _ hp.2),
      (sc _).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one _ hp.2)] at eq
    exact eq ▸ core i _ hp.2
  · push Not at edge
    have openI : p.2 ∈ Ioo W.endMargin (1-W.endMargin) := ⟨by dsimp [W]; linarith [edge.1],
      by dsimp [W]; linarith [edge.2]⟩
    have equal : f =ᶠ[𝓝 p.2] fun z ↦ h i ((A r p).1,z) := by
      filter_upwards [isOpen_Ioo.mem_nhds openI] with z hz
      apply congrArg (h i)
      exact Prod.ext (W.bandMap_one_middle hz.1.le hz.2.le) rfl
    change deriv f p.2 ≠ 0
    rw [equal.deriv_eq,fiber_deriv _ (sm i)]
    exact good i p hp

/-- A jointly smooth inverse for the original longitudinal coordinate, for a
height function regular along every material-width fiber of a closed band. -/
theorem exists_inverse_of_regular_band_height {h : ℝ × ℝ → ℝ} (sm : ContDiff ℝ ∞ h)
    (reg : ∀ p ∈ unitSquare, deriv (fun v ↦ h (p.1,v)) p.2 ≠ 0) :
    ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v ∧ ∀ p ∈ unitSquare, v (p.1,h p) = p.2 := by
  let F (p : ℝ × ℝ) := (p.1,h p)
  have sF : ContDiff ℝ ∞ F := contDiff_fst.prodMk sm
  have emb : InjOn F unitSquare := by
    rintro ⟨w,t⟩ ht ⟨x,u⟩ hu eq
    obtain ⟨rfl,hz⟩ := Prod.mk.inj eq
    have hw := ht.1
    have neq (t u : ℝ) (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (lt : t < u) (same : h (w,t) = h (w,u)) : False := by
      obtain ⟨v,hv,zero⟩ := exists_deriv_eq_zero lt
        ((sm.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn) same
      exact reg (w,v) ⟨hw,ht.1.trans hv.1.le,hv.2.le.trans hu.2⟩ zero
    exact Prod.ext rfl (le_antisymm (not_lt.mp fun lt ↦ neq u t hu.2 ht.2 lt hz.symm)
      (not_lt.mp fun lt ↦ neq t u ht.2 hu.2 lt hz))
  have rank (p : ℝ × ℝ) (hp : p ∈ unitSquare) : Injective (fderiv ℝ F p) := by
    let L := fderiv ℝ h p
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk (sm.differentiable (by decide) p).hasFDerivAt
    apply (injective_iff_map_eq_zero _).2
    rintro ⟨x,y⟩ zero
    rw [show fderiv ℝ F p = _ from hd.fderiv] at zero
    obtain rfl : x = 0 := congrArg Prod.fst zero
    have zy : L (0,y) = 0 := congrArg Prod.snd zero
    rw [show ((0,y) : ℝ × ℝ) = y • (0,1) by simp,map_smul,smul_eq_mul] at zy
    exact Prod.ext rfl ((mul_eq_zero.mp zy).resolve_right ((fiber_deriv _ sm _ _) ▸ reg _ hp))
  obtain ⟨g,sg,left⟩ := exists_smooth_square_inverse sF emb rank
  exact ⟨fun q ↦ (g q).2,sg.snd,fun p hp ↦ congrArg Prod.snd ((left p hp).self_of_nhds)⟩

end Turaev94.RibbonGraphs
