/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CrossingContinuation
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Continuing regular cuts and Morse extrema along a ribbon isotopy

On the smooth extension of each band or annular core, a regular intersection
with a moving cut and a nondegenerate critical point of height each continue as
unique smooth branches. The sign of height velocity at the cut and the Morse
type at the extremum persist.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {k l : ℕ} (I : AmbientIsotopy) (G : RibbonSurface k l) (r : G.Strand)

/-- Height on a moving core as a function of time and the original chart parameter. -/
def movingHeight (x : ℝ × ℝ) : ℝ := (I.movingCore G r x).2.2

theorem contDiff_movingHeight : ContDiff ℝ ∞ (I.movingHeight G r) :=
  (I.contDiff_movingCore G r).snd.snd

/-- Derivative with respect to the strand parameter in a one-parameter family of curves. -/
def strandDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  deriv (fun u ↦ f (x.1, u)) x.2

/-- Equality on an open chart gives equality of the strand derivatives throughout the chart. -/
theorem strandDeriv_eqOn {F H : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    (he : EqOn F H U) : EqOn (strandDeriv F) (strandDeriv H) U := by
  intro x hx
  have mem : ∀ᶠ u in 𝓝 x.2, (x.1, u) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt (ho.mem_nhds hx)
  have eq : (fun u ↦ F (x.1, u)) =ᶠ[𝓝 x.2] (fun u ↦ H (x.1, u)) := mem.mono fun _ h ↦ he h
  exact eq.deriv_eq

/-- The strand derivative is the full differential on the unit parameter vector. -/
theorem strandDeriv_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) :
    strandDeriv f x = fderiv ℝ f x (0, 1) :=
  (hf.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv

theorem contDiff_strandDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (strandDeriv f) := by
  have e : strandDeriv f = _ := funext fun x ↦ strandDeriv_eq_fderiv (hf.differentiable (by decide) x)
  rw [e]
  exact (hf.fderiv_right (m := ∞) (by decide)).clm_apply contDiff_const

/-- Local graph of a regular scalar level in time and strand coordinates. -/
theorem exists_implicit_parameter {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (h : strandDeriv f x ≠ 0) :
    ∃ w : ℝ → ℝ, w x.1 = x.2 ∧ ContDiffAt ℝ ∞ w x.1 ∧
      (∀ᶠ t in 𝓝 x.1, f (t, w t) = f x) ∧
      ∀ᶠ y in 𝓝 x, f y = f x ↔ w y.1 = y.2 := by
  let P := fderiv ℝ f x ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have h₁ : P 1 ≠ 0 := (strandDeriv_eq_fderiv (hf.differentiableAt (by decide))) ▸ h
  have ker : P.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have he := P.map_smul u (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at he
    exact (mul_eq_zero.mp (he.symm.trans hu)).resolve_right h₁
  have onto := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)
  have inv : P.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective P ker (LinearMap.range_eq_top.mpr onto),
      ContinuousLinearEquiv.coe_ofBijective ..⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  exact ⟨hf.implicitFunction hn inv, hf.implicitFunction_apply_self hn inv,
    hf.contDiffAt_implicitFunction hn inv, hf.eventually_apply_implicitFunction hn inv,
    hf.eventually_apply_eq_iff_implicitFunction hn inv⟩

/-- A regular point on a cut of varying height has a unique local continuation.
Its velocity in the height direction retains its sign. -/
theorem exists_regular_cut_branch {τ u : ℝ} {cut : ℝ → ℝ} (hc : ContDiffAt ℝ ∞ cut τ)
    (he : I.movingHeight G r (τ, u) = cut τ)
    (hv : strandDeriv (I.movingHeight G r) (τ, u) ≠ 0) :
    ∃ w : ℝ → ℝ, w τ = u ∧ ContDiffAt ℝ ∞ w τ ∧
      (∀ᶠ t in 𝓝 τ, I.movingHeight G r (t, w t) = cut t ∧
        0 < strandDeriv (I.movingHeight G r) (t, w t) *
          strandDeriv (I.movingHeight G r) (τ, u)) ∧
      ∀ᶠ x in 𝓝 (τ, u), I.movingHeight G r x = cut x.1 ↔ w x.1 = x.2 := by
  let H := I.movingHeight G r
  let f (x : ℝ × ℝ) := H x - cut x.1
  have hH := I.contDiff_movingHeight G r
  have hf : ContDiffAt ℝ ∞ f (τ, u) := hH.contDiffAt.sub (hc.comp _ contDiffAt_fst)
  have hd : strandDeriv f (τ, u) = strandDeriv H (τ, u) :=
    deriv_sub_const (f := fun z ↦ H (τ, z)) (x := u) (cut τ)
  obtain ⟨w, hw, hsm, hroot, huniq⟩ := exists_implicit_parameter hf (hd ▸ hv)
  have hy : ContinuousAt (fun t ↦ (t, w t)) τ := continuousAt_id.prodMk hsm.continuousAt
  have hc' := (contDiff_strandDeriv hH).continuous.continuousAt.comp hy
  have hsign := continuousAt_const.eventually_lt (hc'.mul continuousAt_const)
    (show 0 < strandDeriv H (τ, w τ) * strandDeriv H (τ, u) by
      rw [hw]; exact mul_self_pos.mpr hv)
  refine ⟨w, hw, hsm, ?_, ?_⟩
  · filter_upwards [hroot, hsign] with t ht hs
    exact ⟨sub_eq_zero.mp (ht.trans (sub_eq_zero.mpr he)), hs⟩
  · filter_upwards [huniq] with x hx
    simpa only [f, H, he, sub_self, sub_eq_zero] using hx

/-- A Morse height extremum continues uniquely as a critical point. The
sign of the second derivative distinguishes minima and maxima on the branch. -/
theorem exists_morse_branch {τ u : ℝ}
    (he : strandDeriv (I.movingHeight G r) (τ, u) = 0)
    (hm : strandDeriv (strandDeriv (I.movingHeight G r)) (τ, u) ≠ 0) :
    let H := I.movingHeight G r
    let A := strandDeriv (strandDeriv H)
    ∃ w : ℝ → ℝ, w τ = u ∧ ContDiffAt ℝ ∞ w τ ∧
      (∀ᶠ t in 𝓝 τ, strandDeriv H (t, w t) = 0 ∧
        (0 < A (τ, u) → IsLocalMin (fun z ↦ H (t, z)) (w t) ∧ 0 < A (t, w t)) ∧
        (A (τ, u) < 0 → IsLocalMax (fun z ↦ H (t, z)) (w t) ∧ A (t, w t) < 0)) ∧
      ∀ᶠ x in 𝓝 (τ, u), strandDeriv H x = 0 ↔ w x.1 = x.2 := by
  let H := I.movingHeight G r
  let A := strandDeriv (strandDeriv H)
  have hH := I.contDiff_movingHeight G r
  have hV := contDiff_strandDeriv hH
  obtain ⟨w, hw, hs, hc, hu⟩ := exists_implicit_parameter hV.contDiffAt hm
  have hy : ContinuousAt (fun t ↦ (t, w t)) τ := continuousAt_id.prodMk hs.continuousAt
  have hA := (contDiff_strandDeriv hV).continuous.continuousAt.comp hy
  have hsign := continuousAt_const.eventually_lt (hA.mul continuousAt_const)
    (show 0 < A (τ, w τ) * A (τ, u) by rw [hw]; exact mul_self_pos.mpr hm)
  refine ⟨w, hw, hs, ?_, ?_⟩
  · filter_upwards [hc, hsign] with t ht hpos
    have hcrit := ht.trans he
    have hcont : ContinuousAt (fun z ↦ H (t, z)) (w t) :=
      (hH.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    refine ⟨hcrit, fun hl ↦ ?_, fun hr ↦ ?_⟩
    · have hp := pos_of_mul_pos_left hpos hl.le
      exact ⟨isLocalMin_of_deriv_deriv_pos hp hcrit hcont, hp⟩
    · have hn := neg_of_mul_pos_left hpos hr.le
      exact ⟨isLocalMax_of_deriv_deriv_neg hn hcrit hcont, hn⟩
  · simpa only [he] using hu

end

end Turaev94.RibbonGraphs.AmbientIsotopy
