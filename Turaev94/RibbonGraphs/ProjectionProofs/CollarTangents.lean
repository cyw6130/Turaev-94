/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Height velocity at the free ends

The collar hypothesis prescribes the embedded support near each boundary plane.
Even if a band chart uses nonvertical parameter lines there, its core meets the
plane with nonzero height velocity. The width tangent lies in the free boundary
interval and the length tangent lies in the collar plane. If the latter were
horizontal, the chart would have rank at most one.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter
open scoped Topology

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem eventually_depth_zero {c : ℝ → Space} {t : ℝ}
    (hc : ContinuousAt c t) (hs : MapsTo c (Icc 0 1) G.support)
    (hz : (c t).2.2 = 0 ∨ (c t).2.2 = 1) :
    ∀ᶠ v in 𝓝[Icc (0 : ℝ) 1] t, (c v).2.1 = 0 := by
  obtain ⟨δ, hδ, _, lower, upper⟩ := G.collars
  obtain lo | hi := hz
  · have near : ∀ᶠ v in 𝓝 t, (c v).2.2 < δ :=
      hc.snd.snd.eventually_lt continuousAt_const (lo.trans_lt hδ)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hmem
    have hg := hs hmem
    obtain ⟨_, he⟩ := (lower (c v) ⟨(G.in_slab _ hg).1, hv.le⟩).mp hg
    exact he.2.1
  · have near : ∀ᶠ v in 𝓝 t, 1 - δ < (c v).2.2 :=
      continuousAt_const.eventually_lt hc.snd.snd (hi ▸ sub_lt_self 1 hδ)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hmem
    have hg := hs hmem
    obtain ⟨_, he⟩ := (upper (c v) ⟨hv.le, (G.in_slab _ hg).2⟩).mp hg
    exact he.2.1

/-- The velocity in the depth direction vanishes on a core at a free end. -/
private theorem deriv_depth_eq_zero {c : ℝ → Space} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hc : DifferentiableAt ℝ c t) (hs : MapsTo c (Icc 0 1) G.support)
    (hz : (c t).2.2 = 0 ∨ (c t).2.2 = 1) : deriv (fun v ↦ (c v).2.1) t = 0 := by
  have he : (fun v ↦ (c v).2.1) =ᶠ[𝓝[Icc 0 1] t] fun _ ↦ (0 : ℝ) :=
    G.eventually_depth_zero hc.continuousAt hs hz
  have hh := (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem he ht
  have hu := uniqueDiffOn_Icc_zero_one t ht
  exact (hc.snd.fst.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hh.derivWithin hu)

/-- At a free base the two width derivatives perpendicular to the interval vanish. -/
private theorem width_tangent {b : Fin G.bands} {e : Base} {z : ℝ}
    (free : ∀ p ∈ (G.band b).base e, p.2 = (0,z)) :
    (fderiv ℝ (G.band b).param (1/2, e.coordinate) (1,0)).2 = (0,0) := by
  let B := G.band b
  have hd := (B.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt
    (1/2 : ℝ) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ e.coordinate))
  have hpair := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (1/2 : ℝ) hd
  have he : (fun x : ℝ ↦ (B.param (x,e.coordinate)).2) =ᶠ[𝓝 (1/2 : ℝ)] fun _ ↦ (0,z) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)]
      with x hx
    exact free _ ⟨x, hx, rfl⟩
  exact hpair.unique ((hasDerivAt_const _ (0,z)).congr_of_eventuallyEq he)

/-- At every input or output the derivative of the actual core height is nonzero. -/
theorem deriv_heightFunction_ne_zero_of_free {b : Fin G.bands} {e : Base}
    (free : (∃ i, G.ends (b,e) = .input i) ∨ (∃ j, G.ends (b,e) = .output j)) :
    deriv (G.heightFunction (.inl b)) e.coordinate ≠ 0 := by
  let B := G.band b
  let r : G.Strand := .inl b
  let t := e.coordinate
  have ht : t ∈ Icc (0 : ℝ) 1 := by cases e <;> norm_num [t, Base.coordinate]
  have hm : (1/2 : ℝ) ∈ Icc 0 1 := by norm_num
  obtain ⟨z, hz, base⟩ : ∃ z : ℝ, (z = 0 ∨ z = 1) ∧
      ∀ p ∈ B.base e, p.2 = (0,z) := by
    rcases free with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine ⟨0, Or.inl rfl, fun p hp ↦ ?_⟩
      have he : p ∈ standardInterval i 0 := by simpa only [B, G.base_eq, hi] using hp
      exact Prod.ext he.2.1 he.2.2
    · refine ⟨1, Or.inr rfl, fun p hp ↦ ?_⟩
      have he : p ∈ standardInterval j 1 := by simpa only [B, G.base_eq, hj] using hp
      exact Prod.ext he.2.1 he.2.2
  have wy := G.width_tangent base
  have hs : MapsTo (G.coreCurve r) (Icc 0 1) G.support := by
    intro v hv
    exact Or.inl (Or.inl (mem_iUnion.mpr ⟨b, mem_image_of_mem _
      (show ((1/2 : ℝ), v) ∈ unitSquare from ⟨hm, hv⟩)⟩))
  have hend : (G.coreCurve r t).2.2 = z :=
    congrArg Prod.snd (base _ ⟨1/2, hm, rfl⟩)
  have hc := G.contDiff_coreCurve r
  have dy := G.deriv_depth_eq_zero ht (hc.differentiable (by decide) t) hs (hend ▸ hz)
  let L := fderiv ℝ B.param (1/2,t)
  have hd : HasDerivAt (G.coreCurve r) (L (0,1)) t :=
    (B.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (1/2 : ℝ)).prodMk (hasDerivAt_id t))
  have hpair := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  have d₁ : (L (0,1)).2.1 = 0 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
    t hpair).deriv.symm.trans dy
  intro dz
  have d₂ : (L (0,1)).2.2 = 0 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
    t hpair).deriv.symm.trans dz
  obtain ⟨n, _, hb, _⟩ := G.orientation
  have pos := hb b (1/2,t) ⟨hm, ht⟩
  change 0 < orientedVolume (L (1,0)) (L (0,1)) _ at pos
  have wy' : (L (1,0)).2 = (0,0) := wy
  simp only [orientedVolume, wy', d₁, d₂, mul_zero, zero_mul, sub_zero, sub_self,
    add_zero, lt_self_iff_false] at pos

end Turaev94.RibbonGraphs.RibbonSurface
