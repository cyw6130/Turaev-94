/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.BandCollars
public import Turaev94.RibbonGraphs.Isotopy
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Orientation in the vertical collars

On a shorter collar the tangent plane of every incident patch is the picture
plane. The transverse field chosen by the surface has negative depth there,
so the full positive transverse half-space is precisely the negative-depth
half-space. This description is independent of both chart and field.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

private theorem tangent_depth_zero (P : SmoothPatch) {p : ℝ × ℝ} (hp : p ∈ unitSquare)
    (h : (fun q ↦ (P.param q).2.1) =ᶠ[𝓝[unitSquare] p] fun _ ↦ 0) (u : ℝ × ℝ) :
    (fderiv ℝ P.param p u).2.1 = 0 := by
  let D := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have eq := h.fderivWithin_eq_of_mem (𝕜 := ℝ) hp
  have unique : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  change fderivWithin ℝ (D ∘ P.param) unitSquare p = _ at eq
  rw [fderivWithin_eq_fderiv (unique p hp) ((D.differentiable.comp (P.smooth.differentiable (by decide))) p),
    fderivWithin_const_apply, fderiv_comp p (D.differentiable _) (P.smooth.differentiable (by decide) _),
    D.fderiv] at eq
  exact DFunLike.congr_fun eq u

private theorem orientedVolume_pos_iff {a b v : Space} (ha : a.2.1 = 0) (hb : b.2.1 = 0)
    (hv : v.2.1 < 0) (h : 0 < orientedVolume a b v) (w : Space) :
    0 < orientedVolume a b w ↔ w.2.1 < 0 := by
  have eval (u : Space) : orientedVolume a b u = (a.2.2*b.1 - a.1*b.2.2) * u.2.1 := by
    simp only [orientedVolume, ha, hb]
    ring
  rw [eval] at h ⊢
  have neg : a.2.2*b.1 - a.1*b.2.2 < 0 := (mul_pos_iff.mp h).resolve_left (fun hc ↦ hv.not_gt hc.2) |>.1
  exact ⟨fun hh ↦ ((mul_pos_iff.mp hh).resolve_left (fun hc ↦ neg.not_gt hc.1)).2,
    mul_pos_of_neg_of_neg neg⟩

namespace RibbonSurface

private theorem exists_depth_neg_collar (G : RibbonSurface k l) (v : Space → Space)
    (hv : ContinuousOn v G.support) (e : Base)
    (h : ∀ p ∈ G.support, p.2.2 = e.coordinate → (v p).2.1 < 0) :
    ∃ d > 0, ∀ p ∈ G.support, |p.2.2 - e.coordinate| < d → (v p).2.1 < 0 := by
  let : CompactSpace G.support := isCompact_iff_compactSpace.mp G.isCompact
  let K : Set G.support := {p | 0 ≤ (v p.val).2.1}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp hv).snd.fst).isCompact
  let f (p : G.support) := |p.val.2.2 - e.coordinate|
  have hf : Continuous f := (continuous_subtype_val.snd.snd.sub continuous_const).abs
  have hpos : ∀ p ∈ K, 0 < f p := by
    intro p hp
    exact abs_pos.mpr (sub_ne_zero.mpr (fun he ↦ (h p.val p.property he).not_ge hp))
  obtain ⟨d,hd,hmin⟩ := hK.exists_forall_le' hf.continuousOn hpos
  refine ⟨d, hd, fun p hp hz ↦ ?_⟩
  by_contra! hn
  exact hz.not_ge (hmin ⟨p,hp⟩ hn)

/-- All tangent vectors of any band have zero depth sufficiently close to a boundary
plane, including at corners of the closed parameter square. -/
theorem exists_tangent_collar (G : RibbonSurface k l) (e : Base) :
    ∃ d > 0, ∀ b (p : ℝ × ℝ), p ∈ unitSquare →
      |((G.band b).param p).2.2 - e.coordinate| < d →
      ∀ u, (fderiv ℝ (G.band b).param p u).2.1 = 0 := by
  obtain ⟨a, ha, collar⟩ := G.exists_collar_at_plane e
  refine ⟨a, ha, fun b p hp hx ↦ ?_⟩
  let P := (G.band b).toSmoothPatch
  have hs (q : ℝ × ℝ) (hq : q ∈ unitSquare) : P.param q ∈ G.support :=
    G.band_subset b (mem_image_of_mem _ hq)
  have cont : Continuous (fun q ↦ |(P.param q).2.2 - e.coordinate|) :=
    (P.smooth.continuous.snd.snd.sub continuous_const).abs
  have hnear : ∀ᶠ q in 𝓝 p, |(P.param q).2.2 - e.coordinate| < a :=
    cont.continuousAt.eventually_lt continuousAt_const hx
  apply tangent_depth_zero P hp
  filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with q hq hd
  obtain ⟨i,hi⟩ := (collar _ (G.in_slab _ (hs q hq)) hd.le).1 (hs q hq)
  exact hi.2.1

/-- The positive transverse vectors at a point of a band in a free collar are precisely
those whose depth coordinate is negative. One width works for every band on this plane. -/
theorem exists_band_orientation_collar (G : RibbonSurface k l) (e : Base) :
    ∃ d > 0, ∀ b (x w : Space), |x.2.2 - e.coordinate| < d →
      ((x,w) ∈ (G.band b).orientedSupport ↔ x ∈ (G.band b).support ∧ w.2.1 < 0) := by
  obtain ⟨v, hv, hvb, _, _, hvf⟩ := G.orientation
  have boundary (p : Space) (hp : p ∈ G.support) (hz : p.2.2 = e.coordinate) : (v p).2.1 < 0 := by
    have h := hvf p hp (by cases e with | bottom => exact Or.inl hz | top => exact Or.inr hz)
    simpa [orientedVolume] using h
  obtain ⟨c, hc, depth⟩ := exists_depth_neg_collar G v hv e boundary
  obtain ⟨a, ha, tangent⟩ := G.exists_tangent_collar e
  let d := min c a
  refine ⟨d, lt_min hc ha, fun b x w hx ↦ ?_⟩
  let P := (G.band b).toSmoothPatch
  have orient (p : ℝ × ℝ) (hp : p ∈ unitSquare) (he : P.param p = x) :
      0 < orientedVolume (fderiv ℝ P.param p (1,0)) (fderiv ℝ P.param p (0,1)) w ↔ w.2.1 < 0 := by
    have hs := G.band_subset b (mem_image_of_mem P.param hp)
    have neg := depth (P.param p) hs (by rw [he]; exact hx.trans_le (min_le_left ..))
    have hz := tangent b p hp (by change |(P.param p).2.2 - _| < a; rw [he]; exact hx.trans_le (min_le_right ..))
    exact orientedVolume_pos_iff (hz _) (hz _)
      neg (hvb b p hp) w
  constructor
  · rintro ⟨p,hp,he,hv⟩
    exact ⟨⟨p,hp,he⟩, (orient p hp he).mp hv⟩
  · rintro ⟨⟨p,hp,he⟩,hw⟩
    exact ⟨p,hp,he,(orient p hp he).mpr hw⟩

end RibbonSurface

end Turaev94.RibbonGraphs
