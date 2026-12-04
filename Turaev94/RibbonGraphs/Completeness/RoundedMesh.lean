/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.RoundedCorner
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Inscribed polygonal arcs with rounded vertices

Each internal vertex contributes a smoothed change of velocity. Its contribution
is zero before the rounding window and affine afterwards. Consequently the arc
agrees exactly with each inscribed chord between windows.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff Topology

noncomputable section

/-- A uniform parameter mesh with disjoint symmetric rounding windows. -/
structure RoundedMesh where
  step : ℝ
  radius : ℝ
  radius_pos : 0 < radius
  separated : 2 * radius < step

namespace RoundedMesh

variable (M : RoundedMesh)

theorem step_pos : 0 < M.step := by linarith only [M.radius_pos, M.separated]

/-- Parameter of the `i`-th mesh vertex. -/
def knot (i : ℕ) : ℝ := i * M.step

@[simp] theorem knot_zero : M.knot 0 = 0 := by simp [knot]

theorem knot_succ (i : ℕ) : M.knot (i+1) = M.knot i + M.step := by
  simp [knot, add_mul]

/-- The positive part rounded symmetrically in a window of radius `M.radius`. -/
def hinge (x : ℝ) := (2 * M.radius) * RoundedCorner.primitive ((x + M.radius)/(2 * M.radius))

private theorem hinge_left {x : ℝ} (hx : x ≤ -M.radius) : M.hinge x = 0 := by
  rw [hinge, RoundedCorner.primitive_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by linarith only [M.radius_pos])), mul_zero]

private theorem hinge_right {x : ℝ} (hx : M.radius ≤ x) : M.hinge x = x := by
  have h : 0 < 2*M.radius := by linarith only [M.radius_pos]
  rw [hinge, RoundedCorner.primitive_of_one_le ((one_le_div h).mpr (by linarith))]
  field_simp [M.radius_pos.ne']
  ring

private def weight (x : ℝ) := Real.smoothTransition ((x + M.radius)/(2 * M.radius))

private theorem hasDerivAt_hinge (x : ℝ) : HasDerivAt M.hinge (M.weight x) x := by
  have h := ((RoundedCorner.hasDerivAt_primitive _).comp x
    (((hasDerivAt_id x).add_const M.radius).div_const (2*M.radius))).const_mul (2*M.radius)
  convert h using 1
  · rfl
  · unfold weight
    simp only [id_eq]
    field_simp [M.radius_pos.ne']

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Velocity of the chord from sample `i` to sample `i+1` in the original parameter. -/
def velocity (p : ℕ → V) (i : ℕ) := M.step⁻¹ • (p (i+1) - p i)

/-- The smooth chain of the first `n+1` chords, with the first and last lines extended. -/
def arc (p : ℕ → V) : ℕ → ℝ → V
  | 0, x => p 0 + x • M.velocity p 0
  | n+1, x => arc p n x + M.hinge (x-M.knot (n+1)) •
        (M.velocity p (n+1) - M.velocity p n)

private theorem arc_succ (p : ℕ → V) (n : ℕ) (x : ℝ) :
    M.arc p (n+1) x = M.arc p n x + M.hinge (x-M.knot (n+1)) •
      (M.velocity p (n+1) - M.velocity p n) := rfl

theorem contDiff_arc (p : ℕ → V) (n : ℕ) : ContDiff ℝ ∞ (M.arc p n) := by
  induction n with
  | zero => exact contDiff_const.add (contDiff_id.smul contDiff_const)
  | succ n ih =>
    have hg : ContDiff ℝ ∞ (fun x : ℝ ↦ (x-M.knot (n+1)+M.radius)/(2*M.radius)) :=
      ((contDiff_id.sub contDiff_const).add contDiff_const).div_const _
    exact ih.add ((contDiff_const.mul (RoundedCorner.contDiff_primitive.comp hg)).smul contDiff_const)

private theorem arc_tail (p : ℕ → V) (n : ℕ) {x : ℝ} (hx : M.knot n + M.radius ≤ x) :
    M.arc p n x = p n + (x - M.knot n) • M.velocity p n := by
  induction n with
  | zero => simp only [arc, knot_zero, sub_zero]
  | succ n ih =>
    have prev : M.knot n + M.radius ≤ x := by
      rw [M.knot_succ] at hx; linarith only [hx,M.step_pos]
    rw [M.arc_succ, ih prev, M.hinge_right (by linarith only [hx]), smul_sub, M.knot_succ]
    have h : M.step • M.velocity p n = p (n+1) - p n := by
      rw [velocity, smul_smul, mul_inv_cancel₀ M.step_pos.ne', one_smul]
    rw [show x-(M.knot n + M.step) = (x-M.knot n)-M.step by ring]
    simp only [sub_smul, h]
    abel

private theorem arc_prefix (p : ℕ → V) {i n : ℕ} (hi : i ≤ n) {x : ℝ}
    (hx : x ≤ M.knot (i+1) - M.radius) : M.arc p n x = M.arc p i x := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have mono : M.knot (i+1) ≤ M.knot (n+1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) M.step_pos.le
    rw [M.arc_succ, M.hinge_left (by linarith only [hx,mono]), zero_smul, add_zero, ih]

/-- On each closed interval between consecutive rounding windows the arc is exactly
the line through the two prescribed samples with its original affine parameter. -/
theorem arc_on_chord (p : ℕ → V) {i n : ℕ} (hi : i ≤ n) {x : ℝ}
    (hx : x ∈ Icc (M.knot i+M.radius) (M.knot (i+1)-M.radius)) :
    M.arc p n x = p i + (x-M.knot i) • M.velocity p i :=
  (M.arc_prefix p hi hx.2).trans (M.arc_tail p i hx.1)

/-- Inside an internal window the arc is the symmetric rounding of its two incident
chords in normalized coordinates. -/
theorem arc_on_window (p : ℕ → V) {i n : ℕ} (hi : i+1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (M.knot (i+1)-M.radius) (M.knot (i+1)+M.radius)) :
    M.arc p n x = RoundedCorner.curve (p (i+1)) ((2*M.radius) • M.velocity p i)
      ((2*M.radius) • M.velocity p (i+1)) ((x-M.knot (i+1)+M.radius)/(2*M.radius)) := by
  have after : M.knot i+M.radius ≤ x := by
    have lb := hx.1
    rw [M.knot_succ] at lb
    linarith only [lb,M.separated]
  have before : x ≤ M.knot (i+1+1)-M.radius := by
    rw [M.knot_succ (i+1)]
    linarith only [hx.2,M.separated]
  rw [M.arc_prefix p hi before, M.arc_succ, M.arc_tail p i after]
  let q := (x-M.knot (i+1)+M.radius)/(2*M.radius)
  have shift : (q-1/2)*(2*M.radius) = x - M.knot (i+1) := by
    dsimp only [q]
    field_simp [M.radius_pos.ne']
    ring
  change _ = p (i+1) + (q-1/2) • _ + RoundedCorner.primitive q • _
  rw [← smul_sub, smul_smul, smul_smul, shift, mul_comm (RoundedCorner.primitive q)]
  have Δ : M.step • M.velocity p i = p (i+1) - p i := by
    rw [velocity, smul_smul, mul_inv_cancel₀ M.step_pos.ne', one_smul]
  apply congrArg₂ (· + ·) _ rfl
  rw [M.knot_succ, show x-(M.knot i+M.step) = (x-M.knot i)-M.step by ring,
    sub_smul (x-M.knot i) M.step, Δ]
  abel

theorem arc_zero (p : ℕ → V) (n : ℕ) : M.arc p n 0 = p 0 := by
  rw [M.arc_prefix p (Nat.zero_le n) (by rw [M.knot_succ,M.knot_zero]; linarith only [M.separated,M.radius_pos])]
  simp only [arc, zero_smul, add_zero]

theorem arc_last (p : ℕ → V) (n : ℕ) : M.arc p n (M.knot (n+1)) = p (n+1) := by
  rw [M.arc_tail p n (by rw [M.knot_succ]; linarith only [M.radius_pos,M.separated]),
    M.knot_succ, add_sub_cancel_left, velocity, smul_smul, mul_inv_cancel₀ M.step_pos.ne', one_smul]
  abel

private theorem deriv_arc_succ (p : ℕ → V) (n : ℕ) (x : ℝ) :
    deriv (M.arc p (n+1)) x = deriv (M.arc p n) x +
      M.weight (x-M.knot (n+1)) • (M.velocity p (n+1) - M.velocity p n) := by
  have d := (M.hasDerivAt_hinge _).comp x ((hasDerivAt_id x).sub_const (M.knot (n+1)))
  have prev := ((M.contDiff_arc p n).differentiable (by decide) x).hasDerivAt
  rw [funext (M.arc_succ p n)]
  simpa only [Function.comp_def, Pi.add_def, id_eq, mul_one] using
    (prev.add (d.smul_const (M.velocity p (n+1) - M.velocity p n))).deriv

private theorem deriv_arc_tail (p : ℕ → V) (n : ℕ) {x : ℝ} (hx : M.knot n+M.radius < x) :
    deriv (M.arc p n) x = M.velocity p n := by
  have eq : M.arc p n =ᶠ[𝓝 x] fun u ↦ p n + (u-M.knot n) • M.velocity p n :=
    (lt_mem_nhds hx).mono fun _ hy ↦ M.arc_tail p n hy.le
  rw [eq.deriv_eq]
  simpa only [one_smul, id_eq] using ((((hasDerivAt_id x).sub_const (M.knot n)).smul_const
    (M.velocity p n)).const_add (p n)).deriv

/-- Near a rounding window only the two incident chord velocities enter the derivative.
This estimate holds at its endpoints as well as in the affine part of every chord. -/
theorem norm_deriv_arc_sub_le (p : ℕ → V) (n : ℕ) {x ε : ℝ} {v : V}
    (hx : x ∈ Icc 0 (M.knot (n+1)))
    (bound : ∀ i ≤ n, M.knot i - M.radius ≤ x → x ≤ M.knot (i+1) + M.radius →
      ‖M.velocity p i - v‖ ≤ ε) : ‖deriv (M.arc p n) x - v‖ ≤ ε := by
  induction n with
  | zero =>
    have d : deriv (M.arc p 0) x = M.velocity p 0 := by
      change deriv (fun y ↦ p 0 + y • M.velocity p 0) x = _
      simpa only [one_smul, id_eq] using (((hasDerivAt_id x).smul_const (M.velocity p 0)).const_add (p 0)).deriv
    rw [d]
    exact bound 0 le_rfl (by rw [M.knot_zero]; linarith only [hx.1,M.radius_pos])
      (by linarith only [hx.2,M.radius_pos])
  | succ n ih =>
    rw [M.deriv_arc_succ]
    by_cases left : x ≤ M.knot (n+1)-M.radius
    · rw [weight,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith only [left]) (by linarith only [M.radius_pos])),zero_smul,add_zero]
      exact ih ⟨hx.1,by linarith only [left,M.radius_pos]⟩
        (fun i hi ↦ bound i (Nat.le_succ_of_le hi))
    · have tail : M.knot n+M.radius < x := by
        rw [M.knot_succ] at left
        linarith only [lt_of_not_ge left,M.separated]
      rw [M.deriv_arc_tail p n tail]
      have hn := bound (n+1) le_rfl (le_of_not_ge left)
        (by linarith only [hx.2,M.radius_pos])
      by_cases right : M.knot (n+1)+M.radius ≤ x
      · rw [weight,Real.smoothTransition.one_of_one_le ((one_le_div
          (by linarith only [M.radius_pos])).mpr (by linarith only [right])),one_smul,add_sub_cancel]
        exact hn
      · have ho := bound n (Nat.le_succ n) (by linarith only [tail,M.radius_pos])
          (le_of_not_ge right)
        let w := M.weight (x-M.knot (n+1))
        have lo : 0 ≤ w := Real.smoothTransition.nonneg _
        have hi : w ≤ 1 := Real.smoothTransition.le_one _
        have eq : M.velocity p n + w • (M.velocity p (n+1) - M.velocity p n) - v =
            (1-w) • (M.velocity p n-v) + w • (M.velocity p (n+1)-v) := by
          simp only [sub_smul, smul_sub, one_smul]
          abel
        rw [eq]
        apply (norm_add_le ..).trans
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hi),Real.norm_of_nonneg lo]
        nlinarith only [mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_left hn lo]

private theorem deriv_arc_prefix (p : ℕ → V) {i n : ℕ} (hi : i ≤ n) {x : ℝ}
    (hx : x ≤ M.knot (i+1)-M.radius) :
    deriv (M.arc p n) x = deriv (M.arc p i) x := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have mono : M.knot (i+1) ≤ M.knot (n+1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) M.step_pos.le
    have w : M.weight (x-M.knot (n+1)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith only [hx,mono]) (by linarith only [M.radius_pos]))
    rw [M.deriv_arc_succ,w,zero_smul,add_zero,ih]

private theorem deriv_on_window (p : ℕ → ℝ) {i n : ℕ} (hi : i+1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (M.knot (i+1)-M.radius) (M.knot (i+1)+M.radius)) :
    deriv (M.arc p n) x =
      deriv (RoundedCorner.curve 0 (M.velocity p i) (M.velocity p (i+1)))
        ((x-M.knot (i+1)+M.radius)/(2*M.radius)) := by
  have after : M.knot i+M.radius < x := by
    have lb := hx.1
    rw [M.knot_succ] at lb
    linarith only [lb,M.separated]
  have before : x ≤ M.knot (i+1+1)-M.radius := by
    rw [M.knot_succ (i+1)]
    linarith only [hx.2,M.separated]
  rw [M.deriv_arc_prefix p hi before, M.deriv_arc_succ, M.deriv_arc_tail p i after]
  exact (RoundedCorner.hasDerivAt_curve ..).deriv.symm

/-- Every sign change of the polygonal height slopes contributes precisely one critical
point in its rounding window. The second derivative has the sign of the change in slope. -/
theorem exists_unique_extremum_on_window (p : ℕ → ℝ) {i n : ℕ} (hi : i+1 ≤ n)
    (flip : M.velocity p i * M.velocity p (i+1) < 0) :
    ∃ x ∈ Ioo (M.knot (i+1)-M.radius) (M.knot (i+1)+M.radius),
      deriv (M.arc p n) x = 0 ∧
      0 < deriv (deriv (M.arc p n)) x * (M.velocity p (i+1)-M.velocity p i) ∧
      ∀ y ∈ Icc (M.knot (i+1)-M.radius) (M.knot (i+1)+M.radius),
        deriv (M.arc p n) y = 0 → y = x := by
  let a := M.velocity p i
  let b := M.velocity p (i+1)
  let k := M.knot (i+1)
  let q (x : ℝ) := (x-k+M.radius)/(2*M.radius)
  have pos : 0 < 2*M.radius := by linarith only [M.radius_pos]
  have signs : (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a) := by
    rcases mul_neg_iff.mp flip with h | h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl h
  obtain ⟨u,hu,hzero,hcurv,uniq⟩ := RoundedCorner.exists_unique_height_critical 0 signs
  let x := k-M.radius+(2*M.radius)*u
  have hx : x ∈ Ioo (k-M.radius) (k+M.radius) := by
    dsimp only [x]
    constructor <;> linarith only [mul_pos pos hu.1,mul_lt_mul_of_pos_left hu.2 pos]
  have coord : q x = u := by
    dsimp only [q,x]
    field_simp [M.radius_pos.ne']
    ring
  have germ : deriv (M.arc p n) =ᶠ[𝓝 x] deriv (RoundedCorner.curve 0 a b) ∘ q :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦ M.deriv_on_window p hi (Ioo_subset_Icc_self hy)
  have hq : HasDerivAt q (1/(2*M.radius)) x :=
    ((((hasDerivAt_id x).sub_const k).add_const M.radius).div_const (2*M.radius))
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (deriv (RoundedCorner.curve 0 a b)) :=
    (RoundedCorner.contDiff_curve 0 a b).deriv'
  have chain := (hsm.differentiable (by decide) (q x)).hasDerivAt.comp x hq
  refine ⟨x,hx,germ.eq_of_nhds.trans (by simpa only [Function.comp_apply,coord] using hzero),?_,?_⟩
  · rw [germ.deriv_eq,chain.deriv,coord,mul_right_comm]
    exact mul_pos hcurv (one_div_pos.mpr pos)
  · intro y hy hz
    have ht : q y = u := uniq _ ((M.deriv_on_window p hi hy).symm.trans hz)
    change (y-k+M.radius)/(2*M.radius) = u at ht
    dsimp only [x]
    linarith only [(div_eq_iff pos.ne').mp ht,mul_comm u (2*M.radius)]

/-- With all chord heights nonhorizontal, the critical parameters of the whole rounded arc
can occur only in the open windows of vertices where the slope changes sign. -/
theorem exists_window_of_critical (p : ℕ → ℝ) (n : ℕ) (regular : ∀ i ≤ n, M.velocity p i ≠ 0)
    {x : ℝ} (crit : deriv (M.arc p n) x = 0) :
    ∃ i < n, x ∈ Ioo (M.knot (i+1)-M.radius) (M.knot (i+1)+M.radius) ∧
      M.velocity p i * M.velocity p (i+1) < 0 := by
  induction n with
  | zero =>
    have d : deriv (M.arc p 0) x = M.velocity p 0 := by
      change deriv (fun y ↦ p 0 + y • M.velocity p 0) x = _
      simpa only [one_smul, id_eq] using
        (((hasDerivAt_id x).smul_const (M.velocity p 0)).const_add (p 0)).deriv
    exact (regular 0 le_rfl (d.symm.trans crit)).elim
  | succ n ih =>
    by_cases left : x ≤ M.knot (n+1)-M.radius
    · obtain ⟨i,hi,win,flip⟩ := ih (fun i hi ↦ regular i (Nat.le_succ_of_le hi))
        ((M.deriv_arc_prefix p (Nat.le_succ n) left).symm.trans crit)
      exact ⟨i,Nat.lt_succ_of_lt hi,win,flip⟩
    have after : M.knot n + M.radius < x := by
      rw [M.knot_succ] at left
      linarith only [lt_of_not_ge left,M.separated]
    by_cases right : M.knot (n+1)+M.radius ≤ x
    · rw [M.deriv_arc_succ,M.deriv_arc_tail p n after,weight,
        Real.smoothTransition.one_of_one_le ((one_le_div
          (by linarith only [M.radius_pos])).mpr (by linarith only [right])),one_smul,add_sub_cancel] at crit
      exact (regular (n+1) le_rfl crit).elim
    have win := And.intro (lt_of_not_ge left) (lt_of_not_ge right)
    refine ⟨n,Nat.lt_succ_self n,win,?_⟩
    have hz := (M.deriv_on_window p le_rfl (Ioo_subset_Icc_self win)).symm.trans crit
    rcases (regular n (Nat.le_succ n)).lt_or_gt with ha | ha <;>
      rcases (regular (n+1) le_rfl).lt_or_gt with hb | hb
    · exact (RoundedCorner.deriv_height_ne_zero_of_same_sign 0 (.inr ⟨ha,hb⟩) _ hz).elim
    · exact mul_neg_of_neg_of_pos ha hb
    · exact mul_neg_of_pos_of_neg ha hb
    · exact (RoundedCorner.deriv_height_ne_zero_of_same_sign 0 (.inl ⟨ha,hb⟩) _ hz).elim

/-- On the oscillating side of a horizontal middle-edge event, the rounded
three-chord arc has exactly two simple extrema. Their heights are strictly
ordered by the sign of the middle slope, even for arbitrarily small slopes. -/
theorem exists_two_extrema_of_middle_edge (p : ℕ → ℝ)
    (left : M.velocity p 0 * M.velocity p 1 < 0)
    (right : M.velocity p 1 * M.velocity p 2 < 0) :
    let f := M.arc p 2
    ∃ a b : ℝ, a < b ∧ (∀ y, deriv f y = 0 ↔ y = a ∨ y = b) ∧
      0 < (f b-f a)*M.velocity p 1 ∧
      0 < deriv (deriv f) a * M.velocity p 1 ∧ deriv (deriv f) b * M.velocity p 1 < 0 := by
  let f := M.arc p 2
  let v := M.velocity p 1
  obtain ⟨a,ha,za,ca,ua⟩ := M.exists_unique_extremum_on_window p (n := 2) (i := 0) (by decide) left
  obtain ⟨b,hb,zb,cb,ub⟩ := M.exists_unique_extremum_on_window p (n := 2) (i := 1) (by decide) right
  have sep : M.knot 1 + M.radius < M.knot 2 - M.radius := by
    rw [M.knot_succ 1]; linarith only [M.separated]
  have regular (i : ℕ) (hi : i ≤ 2) : M.velocity p i ≠ 0 := by
    interval_cases i
    · exact left_ne_zero_of_mul left.ne
    · exact right_ne_zero_of_mul left.ne
    · exact right_ne_zero_of_mul right.ne
  have roots (y : ℝ) : deriv f y = 0 ↔ y = a ∨ y = b := by
    refine ⟨fun hy ↦ ?_,fun h ↦ h.elim (fun e ↦ e ▸ za) (fun e ↦ e ▸ zb)⟩
    obtain ⟨i,hi,win,_⟩ := M.exists_window_of_critical p 2 regular hy
    interval_cases i
    · exact .inl (ua y (Ioo_subset_Icc_self win) hy)
    · exact .inr (ub y (Ioo_subset_Icc_self win) hy)
  let c := (M.knot 1 + M.knot 2)/2
  have hc : c ∈ Ioo (M.knot 1+M.radius) (M.knot 2-M.radius) := by
    dsimp only [c]; constructor <;> linarith only [sep]
  have da := ha.2.trans hc.1
  have db := hc.2.trans hb.1
  have mid : deriv f c = v :=
    (M.deriv_arc_prefix p (Nat.le_succ 1) hc.2.le).trans (M.deriv_arc_tail p 1 hc.1)
  have smooth := M.contDiff_arc p 2
  let d := fun y ↦ deriv f y * v
  have cd : Continuous d := (smooth.continuous_deriv (by decide)).mul continuous_const
  have dc : 0 < d c := by
    change 0 < deriv f c * v
    rw [mid]
    exact mul_self_pos.mpr (regular 1 (by decide))
  have sign (y : ℝ) (hy : y ∈ Ioo a b) : 0 < d y := by
    by_contra! neg
    obtain ⟨w,hw,e⟩ := isPreconnected_Ioo.intermediate_value hy (And.intro da db)
      cd.continuousOn (show (0:ℝ) ∈ Icc (d y) (d c) from ⟨neg,dc.le⟩)
    have h := (roots w).mp ((mul_eq_zero.mp e).resolve_right (regular 1 (by decide)))
    exact h.elim hw.1.ne' hw.2.ne
  have ab := da.trans db
  obtain ⟨y,hy,dy⟩ := exists_deriv_eq_slope f ab smooth.continuous.continuousOn
    (smooth.differentiable (by decide)).differentiableOn
  have hot := mul_pos (sign y hy) (sub_pos.mpr ab)
  change 0 < deriv f y * v * (b-a) at hot
  rw [mul_right_comm,(eq_div_iff (sub_ne_zero.mpr ab.ne')).mp dy] at hot
  refine ⟨a,b,ab,roots,hot,?_⟩
  change 0 < deriv (deriv f) a * v ∧ deriv (deriv f) b * v < 0
  change 0 < deriv (deriv f) a * (v - M.velocity p 0) at ca
  change 0 < deriv (deriv f) b * (M.velocity p 2 - v) at cb
  rcases (regular 1 (by decide)).lt_or_gt with h | h
  · have l := pos_of_mul_neg_left left h.le
    have r := pos_of_mul_neg_right right h.le
    exact ⟨mul_pos_of_neg_of_neg (neg_of_mul_pos_left ca (sub_nonpos.mpr (h.le.trans l.le))) h,
      mul_neg_of_pos_of_neg (pos_of_mul_pos_left cb (sub_nonneg.mpr (h.le.trans r.le))) h⟩
  · have l := neg_of_mul_neg_left left h.le
    have r := neg_of_mul_neg_right right h.le
    exact ⟨mul_pos (pos_of_mul_pos_left ca (sub_nonneg.mpr (l.le.trans h.le))) h,
      mul_neg_of_neg_of_pos (neg_of_mul_pos_left cb (sub_nonpos.mpr (r.le.trans h.le))) h⟩

/-- On the monotone side of the same event the three-chord arc has no critical point. -/
theorem deriv_ne_zero_of_middle_edge (p : ℕ → ℝ)
    (left : 0 < M.velocity p 0 * M.velocity p 1)
    (right : 0 < M.velocity p 1 * M.velocity p 2) (x : ℝ) : deriv (M.arc p 2) x ≠ 0 := by
  intro h
  have regular (i : ℕ) (hi : i ≤ 2) : M.velocity p i ≠ 0 := by
    interval_cases i
    · exact left_ne_zero_of_mul left.ne'
    · exact right_ne_zero_of_mul left.ne'
    · exact right_ne_zero_of_mul right.ne'
  obtain ⟨i,hi,_,bad⟩ := M.exists_window_of_critical p 2 regular h
  interval_cases i
  · exact left.asymm bad
  · exact right.asymm bad

end RoundedMesh

end

end Turaev94.RibbonGraphs
