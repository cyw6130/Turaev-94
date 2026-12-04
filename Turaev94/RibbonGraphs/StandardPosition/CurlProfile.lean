/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardStability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Positive integer curls and smooth turn windows

A helicoidal frame makes an integral number of turns over a unit axial
segment. A horizontal translation following its angle and a linear depth
shear contribute a positive term wherever its initial picture Jacobian is
nonpositive. A single radius works uniformly along the entire core.

On a regular height branch the transition is specified in spatial height.
On descending arcs its complement implements the reversed orientation of
the material frame. Each transition extends by the two constant plateaus.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardPosition

open Set
open scoped ContDiff

noncomputable section

/-- Angle of a framed segment making a prescribed integral number of turns. -/
def curlAngle (k : ℤ) (u : ℝ) := (k : ℝ) * (2*Real.pi) * Real.smoothTransition u

theorem contDiff_curlAngle (k : ℤ) : ContDiff ℝ ∞ (curlAngle k) :=
  contDiff_const.mul Real.smoothTransition.contDiff

theorem curlAngle_end_values (k : ℤ) {u : ℝ} (h : u ≤ 0 ∨ 1 ≤ u) :
    Real.cos (curlAngle k u) = 1 ∧ Real.sin (curlAngle k u) = 0 := by
  rcases h with h|h
  · simp [curlAngle,Real.smoothTransition.zero_of_nonpos h]
  · simp [curlAngle,Real.smoothTransition.one_of_one_le h,Real.cos_int_mul_two_pi,Real.sin_eq_zero_iff_cos_eq]

private theorem smoothTransition_strict_derivative {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < deriv Real.smoothTransition t := by
  have d (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹^2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  have e := (d (1-t)).comp t ((hasDerivAt_id t).const_sub 1)
  have q := (d t).div ((d t).add e) (Real.smoothTransition.pos_denom t).ne'
  rw [show deriv Real.smoothTransition t = _ from q.deriv]
  have ht' := sub_pos.mpr ht.2
  have a := expNegInvGlue.pos_of_pos ht.1
  have b := expNegInvGlue.pos_of_pos ht'
  apply div_pos _ (sq_pos_of_pos (Real.smoothTransition.pos_denom t))
  dsimp
  nlinarith only [mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr ht.1)) a) b,
    mul_pos a (mul_pos (sq_pos_of_pos (inv_pos.mpr ht')) b)]

/-- On a compactly supported full turn, one common radial displacement and
a shear of slope equal to the signed turn count make the central Jacobian
positive at every parameter. -/
theorem exists_positive_curl_radius (k : ℤ) : ∃ R > (0 : ℝ), ∀ u,
    0 < Real.cos (curlAngle k u) + R * ((k : ℝ) * deriv (curlAngle k) u) := by
  let v u := (k : ℝ) * deriv (curlAngle k) u
  have eq (u) : v u = (k : ℝ)^2 * (2*Real.pi) * deriv Real.smoothTransition u := by
    have d := (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by decide) u
    change (k : ℝ) * deriv (fun z ↦ _ * Real.smoothTransition z) u = _
    rw [(d.hasDerivAt.const_mul ((k : ℝ)*(2*Real.pi))).deriv]
    ring
  have nonneg (u) : 0 ≤ v u := eq u ▸ mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
    Real.smoothTransition.monotone.deriv_nonneg
  let S := Icc (0 : ℝ) 1 ∩ {u | Real.cos (curlAngle k u) ≤ 0}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_le (contDiff_curlAngle k).cos.continuous continuous_const)
  have cv : Continuous v := continuous_const.mul ((contDiff_curlAngle k).continuous_deriv (by simp))
  have pos u (hu : Real.cos (curlAngle k u) ≤ 0) : 0 < v u := by
    have interior : u ∈ Ioo (0 : ℝ) 1 := by
      by_contra hn
      have eq := (curlAngle_end_values k (show u ≤ 0 ∨ 1 ≤ u by exact (not_and_or.mp hn).imp le_of_not_gt le_of_not_gt)).1
      linarith
    have hk : (k : ℝ) ≠ 0 := fun e ↦ by norm_num [curlAngle,e] at hu
    rw [eq]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hk) (by positivity)) (smoothTransition_strict_derivative interior)
  obtain ⟨δ,hd,lb⟩ := hc.exists_forall_le' cv.continuousOn (fun u hu ↦ pos u hu.2)
  let R := 1+1/δ
  have hr : 0 < R := by dsimp [R]; positivity
  refine ⟨R,hr,fun u ↦ ?_⟩
  change 0 < Real.cos _ + R*v u
  by_cases h : 0 < Real.cos (curlAngle k u)
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hr.le (nonneg u))
  · have inside : u ∈ Icc (0 : ℝ) 1 := by
      by_contra hn
      have eq := (curlAngle_end_values k (show u ≤ 0 ∨ 1 ≤ u by
        exact (not_and_or.mp hn).imp (fun h ↦ (lt_of_not_ge h).le) (fun h ↦ (lt_of_not_ge h).le))).1
      exact h (eq ▸ zero_lt_one)
    have hR : 1 < R*δ := by dsimp [R]; field_simp; linarith
    linarith [Real.neg_one_le_cos (curlAngle k u),mul_le_mul_of_nonneg_left (lb u ⟨inside,le_of_not_gt h⟩) hr.le]

end

end Turaev94.RibbonGraphs.StandardPosition

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Filter
open scoped ContDiff Topology

private theorem extend_turn_plateaus {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) {a b : ℝ}
    (ab : a < b) (lo : f =ᶠ[𝓝 a] fun _ ↦ 0) (hi : f =ᶠ[𝓝 b] fun _ ↦ 1) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ EqOn v f (Icc a b) ∧
      (∀ t < a, v t = 0) ∧ ∀ t > b, v t = 1 := by
  let v t := if t < a then 0 else if b < t then 1 else f t
  have left {t} (h : t < a) : v =ᶠ[𝓝 t] fun _ ↦ 0 :=
    (eventually_lt_nhds h).mono fun s hs ↦ by simp [v,hs]
  have right {t} (h : b < t) : v =ᶠ[𝓝 t] fun _ ↦ 1 :=
    (eventually_gt_nhds h).mono fun s hs ↦ by simp [v,(ab.trans hs).not_gt,hs]
  refine ⟨v,contDiff_iff_contDiffAt.mpr (fun t ↦ ?_),fun t ht ↦ by simp [v,ht.1.not_gt,ht.2.not_gt],
    fun _ h ↦ (left h).self_of_nhds,fun _ h ↦ (right h).self_of_nhds⟩
  rcases lt_trichotomy t a with h|rfl|h
  · exact contDiffAt_const.congr_of_eventuallyEq (left h)
  · apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
    filter_upwards [lo,eventually_lt_nhds ab] with s hs hb
    simp [v,hb.not_gt,show f s = 0 from hs]
  · rcases lt_trichotomy t b with g|rfl|g
    · exact sf.contDiffAt.congr_of_eventuallyEq (((eventually_gt_nhds h).and (eventually_lt_nhds g)).mono
        fun s hs ↦ by simp [v,hs.1.not_gt,hs.2.not_gt])
    · apply contDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [hi,eventually_gt_nhds h] with s hs ha
      simp [v,ha.not_gt,show f s = 1 from hs]
    · exact contDiffAt_const.congr_of_eventuallyEq (right g)

/-- Choose a closed interval within a prescribed regular germ and, for every
sufficiently small spatial scale, a smooth parameter profile with the
correct axial phase for either direction of travel. -/
theorem exists_turn_window {z : ℝ → ℝ} (sz : ContDiff ℝ ∞ z) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (nz : deriv z u ≠ 0) {B : Set ℝ} (nb : B ∈ 𝓝 u) :
    ∃ a b, u ∈ Ioo a b ∧ Icc a b ⊆ B ∧ Icc a b ⊆ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧
        (v =ᶠ[𝓝 0] fun _ ↦ 0) ∧ (v =ᶠ[𝓝 1] fun _ ↦ 1) ∧
        (∀ t ∉ Icc a b, v t = 0 ∨ v t = 1) ∧ ∀ t ∈ Icc a b,
          let w := Real.smoothTransition ((z t-z u)/h)
          (0 < deriv z t ∧ v t = w) ∨ (deriv z t < 0 ∧ v t = 1-w) := by
  have cd := (contDiff_infty_iff_deriv.mp sz).2.continuous
  let D := {t | 0 < deriv z t * deriv z u}
  have hd : D ∈ 𝓝 u := (isOpen_lt continuous_const (cd.mul continuous_const)).mem_nhds (mul_self_pos.mpr nz)
  obtain ⟨a,b,_,hab,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem (inter_mem nb (isOpen_Ioo.mem_nhds hu)) hd)
  have inner : u ∈ Ioo a b := by rwa [← interior_Icc,mem_interior_iff_mem_nhds]
  have ab := inner.1.trans inner.2
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  refine ⟨a,b,inner,fun _ ht ↦ (sub ht).1.1,fun _ ht ↦ (sub ht).1.2,?_⟩
  let w (h t : ℝ) := Real.smoothTransition ((z t-z u)/h)
  have sw (h : ℝ) : ContDiff ℝ ∞ (w h) := Real.smoothTransition.contDiff.comp ((sz.sub contDiff_const).div_const _)
  have zero {t h : ℝ} (hp : 0 < h) (lt : z t < z u) : w h =ᶠ[𝓝 t] fun _ ↦ 0 :=
    Filter.mem_of_superset ((isOpen_lt sz.continuous continuous_const).mem_nhds lt) <|
      fun s hs ↦ Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) hp.le)
  have one {t h : ℝ} (hp : 0 < h) (lt : h < z t-z u) : w h =ᶠ[𝓝 t] fun _ ↦ 1 :=
    Filter.mem_of_superset ((isOpen_lt continuous_const (sz.continuous.sub continuous_const)).mem_nhds lt) <| fun s hs ↦ Real.smoothTransition.one_of_one_le ((one_le_div hp).mpr hs.le)
  have finish {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (lo : f =ᶠ[𝓝 a] fun _ ↦ 0) (hi : f =ᶠ[𝓝 b] fun _ ↦ 1) :=
    extend_turn_plateaus sf ab lo hi
  have complete {v : ℝ → ℝ} (lo : ∀ t < a, v t = 0) (hi : ∀ t > b, v t = 1) :
      (v =ᶠ[𝓝 0] fun _ ↦ 0) ∧ (v =ᶠ[𝓝 1] fun _ ↦ 1) ∧ ∀ t ∉ Icc a b, v t = 0 ∨ v t = 1 := by
    refine ⟨(eventually_lt_nhds (sub ha).1.2.1).mono lo,(eventually_gt_nhds (sub hb).1.2.2).mono hi,?_⟩
    intro t ht
    by_cases g : t < a
    · exact Or.inl (lo _ g)
    · exact Or.inr (hi _ (lt_of_not_ge (fun h ↦ ht ⟨le_of_not_gt g,h⟩)))
  rcases lt_or_gt_of_ne nz with down|up
  · have vel (t) (ht : t ∈ Icc a b) : deriv z t < 0 := neg_of_mul_pos_left (sub ht).2 down.le
    have m := strictAntiOn_of_deriv_neg (convex_Icc a b) sz.continuous.continuousOn (fun t ht ↦ vel t (interior_subset ht))
    have ca := m ha ⟨inner.1.le,inner.2.le⟩ inner.1
    have cb := m ⟨inner.1.le,inner.2.le⟩ hb inner.2
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (sub_pos.mpr ca)).filter_mono nhdsWithin_le_nhds] with h hp small
    obtain ⟨v,sv,eq,lo,hi⟩ := finish (contDiff_const.sub (sw h))
      ((one hp small).mono fun s hs ↦ by change 1-w h s = 0; rw [show w h s = 1 from hs]; ring)
      ((zero hp cb).mono fun s hs ↦ by change 1-w h s = 1; rw [show w h s = 0 from hs,sub_zero])
    exact ⟨v,sv,(complete lo hi).1,(complete lo hi).2.1,(complete lo hi).2.2,fun t ht ↦ Or.inr ⟨vel t ht,eq ht⟩⟩
  · have vel (t) (ht : t ∈ Icc a b) : 0 < deriv z t := pos_of_mul_pos_left (sub ht).2 up.le
    have m := strictMonoOn_of_deriv_pos (convex_Icc a b) sz.continuous.continuousOn (fun t ht ↦ vel t (interior_subset ht))
    have ca := m ha ⟨inner.1.le,inner.2.le⟩ inner.1
    have cb := m ⟨inner.1.le,inner.2.le⟩ hb inner.2
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (sub_pos.mpr cb)).filter_mono nhdsWithin_le_nhds] with h hp small
    obtain ⟨v,sv,eq,lo,hi⟩ := finish (sw h) (zero hp ca) (one hp small)
    exact ⟨v,sv,(complete lo hi).1,(complete lo hi).2.1,(complete lo hi).2.2,fun t ht ↦ Or.inl ⟨vel t ht,eq ht⟩⟩

end Turaev94.RibbonGraphs.StandardPosition
