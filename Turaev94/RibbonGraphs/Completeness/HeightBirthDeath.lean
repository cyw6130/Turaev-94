/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.HeightContinuation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The local birth or death of two height extrema

Use the strand derivative of height as the level equation. In a chart where
this velocity has positive second strand derivative, its minimum continues
smoothly in time. The minimum value crosses zero transversely. On the side
where it is negative there are exactly two simple roots, with opposite
derivative signs. On the other side there are none.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set Filter
open scoped ContDiff Topology

noncomputable section

private theorem monotone_halves {f : ℝ → ℝ} {l m r : ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : m ∈ Ioo l r) (hz : deriv f m = 0)
    (hc : ∀ u ∈ Icc l r, 0 < deriv (deriv f) u) :
    StrictAntiOn f (Icc l m) ∧ StrictMonoOn f (Icc m r) ∧
      (∀ u ∈ Ico l m, deriv f u < 0) ∧ ∀ u ∈ Ioc m r, 0 < deriv f u := by
  have hd := strictMonoOn_of_deriv_pos (convex_Icc l r)
    (contDiff_infty_iff_deriv.mp hf).2.continuous.continuousOn (fun u hu ↦ hc u (interior_subset hu))
  have left (u) (hu : u ∈ Ico l m) : deriv f u < 0 := hz ▸
    hd ⟨hu.1, hu.2.le.trans hm.2.le⟩ ⟨hm.1.le, hm.2.le⟩ hu.2
  have right (u) (hu : u ∈ Ioc m r) : 0 < deriv f u := hz ▸
    hd ⟨hm.1.le, hm.2.le⟩ ⟨hm.1.le.trans hu.1.le, hu.2⟩ hu.1
  refine ⟨strictAntiOn_of_deriv_neg (convex_Icc l m) hf.continuous.continuousOn ?_,
    strictMonoOn_of_deriv_pos (convex_Icc m r) hf.continuous.continuousOn ?_, left, right⟩
  · intro u hu
    rw [interior_Icc] at hu
    exact left u ⟨hu.1.le, hu.2⟩
  · intro u hu
    rw [interior_Icc] at hu
    exact right u ⟨hu.1, hu.2.le⟩

private theorem roots_on_halves {f : ℝ → ℝ} {l m r : ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : m ∈ Ioo l r) (hz : deriv f m = 0) (hc : ∀ u ∈ Icc l r, 0 < deriv (deriv f) u)
    (hl : 0 < f l) (hr : 0 < f r) :
    (0 < f m → ∀ u ∈ Icc l r, f u ≠ 0) ∧
      (f m < 0 → ∃ a ∈ Ioo l m, ∃ b ∈ Ioo m r, deriv f a < 0 ∧ 0 < deriv f b ∧
        ∀ u ∈ Icc l r, f u = 0 ↔ u = a ∨ u = b) := by
  obtain ⟨left, right, neg, pos⟩ := monotone_halves hf hm hz hc
  constructor
  · intro hp u hu
    rcases le_total u m with h | h
    · exact (hp.trans_le (left.antitoneOn ⟨hu.1, h⟩ ⟨hm.1.le, le_rfl⟩ h)).ne'
    · exact (hp.trans_le (right.monotoneOn ⟨le_rfl, hm.2.le⟩ ⟨h, hu.2⟩ h)).ne'
  · intro hn
    obtain ⟨a, ha, ea⟩ := intermediate_value_Icc' hm.1.le hf.continuous.continuousOn
      (show 0 ∈ Icc (f m) (f l) from ⟨hn.le, hl.le⟩)
    obtain ⟨b, hb, eb⟩ := intermediate_value_Icc hm.2.le hf.continuous.continuousOn
      (show 0 ∈ Icc (f m) (f r) from ⟨hn.le, hr.le⟩)
    have la := ha.1.lt_of_ne fun h ↦ hl.ne' (h ▸ ea)
    have am := ha.2.lt_of_ne fun h ↦ hn.ne (h ▸ ea)
    have mb := hb.1.lt_of_ne fun h ↦ hn.ne (h ▸ eb)
    have br := hb.2.lt_of_ne fun h ↦ hr.ne' (h ▸ eb)
    refine ⟨a, ⟨la, am⟩, b, ⟨mb, br⟩, neg a ⟨ha.1, am⟩, pos b ⟨mb, hb.2⟩, ?_⟩
    intro u hu
    refine ⟨fun he ↦ ?_, ?_⟩
    · rcases le_total u m with h | h
      · exact Or.inl (left.injOn ⟨hu.1, h⟩ ha (he.trans ea.symm))
      · exact Or.inr (right.injOn ⟨h, hu.2⟩ hb (he.trans eb.symm))
    · rintro (rfl | rfl) <;> assumption

/-- At a simple fold of the velocity, the minimum value has nonzero time
derivative. Its positive and negative sides have respectively zero and two
simple roots in a fixed parameter interval. One can apply this to the negative
of the velocity when the second strand derivative is negative. -/
theorem exists_birth_death_interval {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) {τ u : ℝ}
    (hv : V (τ, u) = 0) (ha : strandDeriv V (τ, u) = 0)
    (hu : 0 < strandDeriv (strandDeriv V) (τ, u)) (ht : fderiv ℝ V (τ, u) (1, 0) ≠ 0) :
    ∃ l r : ℝ, u ∈ Ioo l r ∧ ∃ c : ℝ → ℝ, c τ = 0 ∧ ContDiffAt ℝ ∞ c τ ∧
      deriv c τ = fderiv ℝ V (τ, u) (1, 0) ∧ deriv c τ ≠ 0 ∧
      ∀ᶠ t in 𝓝 τ,
        (0 < c t → ∀ w ∈ Icc l r, V (t, w) ≠ 0) ∧
        (c t < 0 → ∃ a b : ℝ, l < a ∧ a < b ∧ b < r ∧
          strandDeriv V (t, a) < 0 ∧ 0 < strandDeriv V (t, b) ∧
          ∀ w ∈ Icc l r, V (t, w) = 0 ↔ w = a ∨ w = b) := by
  let A := strandDeriv V
  have hA := contDiff_strandDeriv hV
  obtain ⟨m, hm, hsm, hcrit, _⟩ := exists_implicit_parameter hA.contDiffAt hu.ne'
  let c (t : ℝ) := V (t, m t)
  have dc : deriv c τ = fderiv ℝ V (τ, u) (1, 0) := by
    have d := (hV.differentiable (by decide) (τ, m τ)).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_id τ).prodMk (hsm.differentiableAt (by decide)).hasDerivAt)
    change deriv (V ∘ fun t ↦ (t, m t)) τ = _
    erw [d.deriv]
    change m τ = u at hm
    rw [hm]
    have he : ((1, deriv m τ) : ℝ × ℝ) = (1, 0) + deriv m τ • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [he, map_add, map_smul, ← strandDeriv_eq_fderiv (hV.differentiable (by decide) (τ, u)),
      ha, smul_zero, add_zero]
  have hc := (contDiff_strandDeriv hA).continuous
  have hp : {x | 0 < strandDeriv A x} ∈ 𝓝 (τ, u) :=
    continuousAt_const.eventually_lt hc.continuousAt hu
  obtain ⟨T, hT, U, hU, sub⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨p, q, hpq, inU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨l, hpl, hlu⟩ := exists_between hpq.1
  obtain ⟨r, hur, hrq⟩ := exists_between hpq.2
  have pos (t) (htt : t ∈ T) (w) (hw : w ∈ Icc l r) : 0 < strandDeriv A (t, w) :=
    sub ⟨htt, inU ⟨hpl.trans_le hw.1, hw.2.trans_lt hrq⟩⟩
  have smooth (t : ℝ) : ContDiff ℝ ∞ (fun z ↦ V (t, z)) := hV.comp (contDiff_prodMk_right t)
  obtain ⟨left, right, _⟩ := monotone_halves (smooth τ) ⟨hlu, hur⟩ ha (pos τ (mem_of_mem_nhds hT))
  have hleft : 0 < V (τ, l) := hv ▸ left ⟨le_rfl, hlu.le⟩ ⟨hlu.le, le_rfl⟩ hlu
  have hright : 0 < V (τ, r) := hv ▸ right ⟨le_rfl, hur.le⟩ ⟨hur.le, le_rfl⟩ hur
  have near (z : ℝ) (h : 0 < V (τ, z)) : ∀ᶠ t in 𝓝 τ, 0 < V (t, z) :=
    continuousAt_const.eventually_lt
      (hV.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt h
  change m τ = u at hm
  have center : ∀ᶠ t in 𝓝 τ, m t ∈ Ioo l r := hsm.continuousAt
    (Ioo_mem_nhds (hm.symm ▸ hlu) (hm.symm ▸ hur))
  refine ⟨l, r, ⟨hlu, hur⟩, c, (show c τ = 0 by simpa only [c, hm] using hv), hV.contDiffAt.comp τ (contDiffAt_id.prodMk hsm),
    dc, dc ▸ ht, ?_⟩
  filter_upwards [hT, hcrit, near l hleft, near r hright, center] with t htt he hl hr hc'
  obtain ⟨no, two⟩ := roots_on_halves (smooth t) hc' (he.trans ha) (pos t htt) hl hr
  refine ⟨no, fun hneg ↦ ?_⟩
  obtain ⟨a, hab, b, hbr, hn, hp, hroots⟩ := two hneg
  exact ⟨a, b, hab.1, hab.2.trans hbr.1, hbr.2, hn, hp, hroots⟩

private theorem strandDeriv_scale {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) (k : ℝ) :
    strandDeriv (fun x ↦ k * V x) = fun x ↦ k * strandDeriv V x := by
  funext x
  have hd := ((hV.comp (contDiff_prodMk_right x.1)).differentiable (by decide) x.2).hasDerivAt
  exact (hd.const_mul k).deriv

/-- At a simple fold, the nearby zero set of the scalar equation has either no
points or exactly two roots with opposite slopes. -/
theorem exists_simple_fold_interval {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) {τ u : ℝ}
    (hv : V (τ, u) = 0) (ha : strandDeriv V (τ, u) = 0)
    (hu : strandDeriv (strandDeriv V) (τ, u) ≠ 0) (ht : fderiv ℝ V (τ, u) (1, 0) ≠ 0) :
    ∃ l r : ℝ, u ∈ Ioo l r ∧ ∃ c : ℝ → ℝ, c τ = 0 ∧ ContDiffAt ℝ ∞ c τ ∧ deriv c τ ≠ 0 ∧
      ∀ᶠ t in 𝓝 τ, (0 < c t → ∀ w ∈ Icc l r, V (t, w) ≠ 0) ∧
        (c t < 0 → ∃ a b : ℝ, l < a ∧ a < b ∧ b < r ∧
          (∀ w ∈ Icc l r, V (t, w) = 0 ↔ w = a ∨ w = b) ∧
          strandDeriv V (t, a) * strandDeriv V (t, b) < 0) := by
  let A := strandDeriv V
  let k := strandDeriv A (τ, u)
  let W := fun x ↦ k * V x
  have hA := contDiff_strandDeriv hV
  have hW : ContDiff ℝ ∞ W := contDiff_const.mul hV
  have h₁ : strandDeriv W = fun x ↦ k * A x := strandDeriv_scale hV k
  have h₂ : strandDeriv (strandDeriv W) (τ, u) = k * k := by
    rw [h₁, strandDeriv_scale hA]
  have hd := ((hV.differentiable (by decide) (τ, u)).hasFDerivAt.const_mul k).fderiv
  have time : fderiv ℝ W (τ, u) (1, 0) ≠ 0 := by
    erw [hd]
    exact mul_ne_zero hu ht
  obtain ⟨l, r, hbox, c, hc, hsm, _, hreg, h⟩ := exists_birth_death_interval hW
    (show W (τ, u) = 0 by rw [show W (τ,u) = k * V (τ,u) from rfl, hv, mul_zero])
    (by rw [h₁]; exact mul_eq_zero.mpr (.inr ha))
    (h₂ ▸ mul_self_pos.mpr hu) time
  refine ⟨l, r, hbox, c, hc, hsm, hreg, ?_⟩
  filter_upwards [h] with t hf
  have he (z : ℝ) : W (t, z) = 0 ↔ V (t, z) = 0 :=
    ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hu, fun h ↦ mul_eq_zero.mpr (.inr h)⟩
  refine ⟨fun ht w hw hzero ↦ hf.1 ht w hw ((he w).mpr hzero), fun hn ↦ ?_⟩
  obtain ⟨a, b, hla, hab, hbr, hneg, hpos, hroots⟩ := hf.2 hn
  rw [h₁] at hneg hpos
  have root (w) (hw : w ∈ Icc l r) := (he w).symm.trans (hroots w hw)
  refine ⟨a, b, hla, hab, hbr, root, ?_⟩
  rcases lt_or_gt_of_ne hu with hk | hk
  · exact mul_neg_of_pos_of_neg (pos_of_mul_neg_right hneg hk.le) (neg_of_mul_pos_right hpos hk.le)
  · exact mul_neg_of_neg_of_pos (neg_of_mul_neg_right hneg hk.le) (pos_of_mul_pos_right hpos hk.le)

/-- A simple degenerate critical point of the actual height has a neighborhood
in which one side of the singular time has no critical points and the other
has exactly two, one nondegenerate minimum and one nondegenerate maximum.
The function `c` is a local time coordinate centered at the singular value. -/
theorem exists_height_birth_death_interval {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {τ u : ℝ}
    (hv : strandDeriv H (τ, u) = 0) (ha : strandDeriv (strandDeriv H) (τ, u) = 0)
    (hu : strandDeriv (strandDeriv (strandDeriv H)) (τ, u) ≠ 0)
    (ht : fderiv ℝ (strandDeriv H) (τ, u) (1, 0) ≠ 0) :
    ∃ l r : ℝ, u ∈ Ioo l r ∧ ∃ c : ℝ → ℝ, c τ = 0 ∧ ContDiffAt ℝ ∞ c τ ∧ deriv c τ ≠ 0 ∧
      ∀ᶠ t in 𝓝 τ,
        (0 < c t → ∀ w ∈ Icc l r, strandDeriv H (t, w) ≠ 0) ∧
        (c t < 0 → ∃ a b : ℝ, l < a ∧ a < b ∧ b < r ∧
          (∀ w ∈ Icc l r, strandDeriv H (t, w) = 0 ↔ w = a ∨ w = b) ∧
          strandDeriv (strandDeriv H) (t, a) * strandDeriv (strandDeriv H) (t, b) < 0 ∧
          ((IsLocalMin (fun z ↦ H (t, z)) a ∧ IsLocalMax (fun z ↦ H (t, z)) b) ∨
           (IsLocalMax (fun z ↦ H (t, z)) a ∧ IsLocalMin (fun z ↦ H (t, z)) b))) := by
  obtain ⟨l, r, hbox, c, hc, hsm, hreg, h⟩ :=
    exists_simple_fold_interval (contDiff_strandDeriv hH) hv ha hu ht
  refine ⟨l, r, hbox, c, hc, hsm, hreg, ?_⟩
  filter_upwards [h] with t hf
  refine ⟨hf.1, fun hn ↦ ?_⟩
  obtain ⟨a, b, hla, hab, hbr, root, slopes⟩ := hf.2 hn
  have ra := (root a ⟨hla.le, (hab.trans hbr).le⟩).mpr (Or.inl rfl)
  have rb := (root b ⟨(hla.trans hab).le, hbr.le⟩).mpr (Or.inr rfl)
  have cont := (hH.comp (contDiff_prodMk_right t)).continuous
  refine ⟨a, b, hla, hab, hbr, root, slopes, ?_⟩
  rcases mul_neg_iff.mp slopes with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨isLocalMin_of_deriv_deriv_pos h₁ ra cont.continuousAt,
      isLocalMax_of_deriv_deriv_neg h₂ rb cont.continuousAt⟩
  · exact Or.inr ⟨isLocalMax_of_deriv_deriv_neg h₁ ra cont.continuousAt,
      isLocalMin_of_deriv_deriv_pos h₂ rb cont.continuousAt⟩


end

end Turaev94.RibbonGraphs.AmbientIsotopy
