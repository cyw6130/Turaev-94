/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.RoundedMesh
public import Turaev94.RibbonGraphs.Completeness.HeightBirthDeath
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# A rounded moving vertex passing a fixed line

Apply a linear functional normal to the fixed line to the three vertices.
Throughout the rounding window the derivative in time of the signed projection
is a strictly positive multiple of the middle vertex's normal velocity. An
interior tangency at opposite incident slopes is therefore a simple fold.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RoundedCorner

open Set Filter
open scoped ContDiff Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two fixed neighbors and the moving middle vertex determine the normalized
rounded arc. The ratio is the window length divided by the mesh step. -/
def sweptCurve (l r p v : V) (k : ℝ) (x : ℝ × ℝ) : V :=
  let q := p + x.1 • v
  curve q (k • (q-l)) (k • (r-q)) x.2

theorem map_sweptCurve {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    (l r p v : V) (k : ℝ) (x : ℝ × ℝ) :
    L (sweptCurve l r p v k x) = sweptCurve (L l) (L r) (L p) (L v) k x := by
  simp only [sweptCurve, map_curve, map_add, map_smul, map_sub]

/-- Exact identification with the mesh chart when just its middle vertex moves. -/
theorem sweptCurve_eq_arc_on_window (M : RoundedMesh) (P : ℝ → ℕ → V) {i n : ℕ}
    (hi : i+1 ≤ n) {l r p v : V} {t y : ℝ} (left : P t i = l)
    (middle : P t (i+1) = p + t • v) (right : P t (i+2) = r)
    (hy : y ∈ Icc (M.knot (i+1)-M.radius) (M.knot (i+1)+M.radius)) :
    sweptCurve l r p v ((2*M.radius)/M.step) (t,(y-M.knot (i+1)+M.radius)/(2*M.radius)) =
      M.arc (P t) n y := by
  rw [M.arc_on_window (P t) hi hy]
  simp only [sweptCurve, RoundedMesh.velocity, smul_smul, div_eq_mul_inv, left, middle, right]

private def vertexWeight (k u : ℝ) := 1+k*(u-1/2-2*primitive u)

private theorem vertexWeight_pos {k u : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < vertexWeight k u := by
  have leu : primitive u ≤ u := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..u, (1:ℝ) := intervalIntegral.integral_mono_on hu.1
        (Real.smoothTransition.continuous.intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..) (fun x _ ↦ Real.smoothTransition.le_one x)
      _ = _ := by simp
  have mono : Monotone primitive := monotone_of_deriv_nonneg
    (fun x ↦ (hasDerivAt_primitive x).differentiableAt)
    (fun x ↦ (hasDerivAt_primitive x).deriv ▸ Real.smoothTransition.nonneg x)
  have half := mono hu.2
  rw [primitive_of_one_le le_rfl] at half
  dsimp only [vertexWeight]
  have h : -1 ≤ u-1/2-2*primitive u := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left h hk.1.le,hk.2]

private theorem smooth_sweptCurve (l r p v k : ℝ) : ContDiff ℝ ∞ (sweptCurve l r p v k) := by
  unfold sweptCurve curve
  have smooth : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ primitive x.2) := contDiff_primitive.comp contDiff_snd
  dsimp only
  fun_prop

private theorem time_affine (l r p v k t u : ℝ) :
    sweptCurve l r p v k (t,u) =
      sweptCurve l r p v k (0,u) + t*v*vertexWeight k u := by
  dsimp [sweptCurve, curve, vertexWeight, smul_eq_mul]
  ring

private theorem extreme_of_critical {p a b u : ℝ} (hz : deriv (curve p a b) u = 0) :
    IsMinOn (curve p a b) univ u ∨ IsMaxOn (curve p a b) univ u := by
  have sm := contDiff_curve p a b
  have diff := sm.differentiable (by decide)
  have d (w : ℝ) : deriv (curve p a b) w = a + Real.smoothTransition w * (b-a) :=
    (hasDerivAt_curve ..).deriv
  rcases le_total a b with h | h
  · have mono : Monotone (deriv (curve p a b)) := fun x y xy ↦ by
      rw [d x,d y]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone xy)
        (sub_nonneg.mpr h)) a
    exact .inl (isMinOn_univ_of_deriv sm.continuous.continuousAt diff.differentiableOn
      diff.differentiableOn (fun _ hw ↦ (mono (le_of_lt hw)).trans_eq hz)
      (fun _ hw ↦ hz ▸ mono (le_of_lt hw)))
  · have anti : Antitone (deriv (curve p a b)) := fun x y xy ↦ by
      rw [d x,d y]
      exact add_le_add_right (mul_le_mul_of_nonpos_right (Real.smoothTransition.monotone xy)
        (sub_nonpos.mpr h)) a
    exact .inr (isMaxOn_univ_of_deriv sm.continuous.continuousAt diff.differentiableOn
      diff.differentiableOn (fun _ hw ↦ hz ▸ anti (le_of_lt hw))
      (fun _ hw ↦ (anti (le_of_lt hw)).trans_eq hz))

/-- During a straight sweep transverse to a fixed line there are at most two times when
the rounded window meets that line tangentially. The bound includes horizontal or flat
contact in the normal coordinate and does not require any general-position hypothesis on
the two fixed neighbors. -/
theorem exists_finset_sweptCurve_tangencies (l r p v k z : ℝ) (hv : v ≠ 0)
    (hk : k ∈ Ioo (0:ℝ) 1) :
    ∃ T : Finset ℝ, T.card ≤ 2 ∧ ∀ t u, u ∈ Icc (0:ℝ) 1 →
      sweptCurve l r p v k (t,u) = z →
      AmbientIsotopy.strandDeriv (sweptCurve l r p v k) (t,u) = 0 → t ∈ T := by
  classical
  let F := sweptCurve l r p v k
  let U := Icc (0:ℝ) 1
  let T (min : Bool) := {t : ℝ | ∃ u ∈ U, F (t,u) = z ∧
    ∀ w ∈ U, if min then z ≤ F (t,w) else F (t,w) ≤ z}
  have ordered {s t : ℝ} (lt : s*v < t*v) {w : ℝ} (hw : w ∈ U) : F (s,w) < F (t,w) := by
    dsimp only [F]
    rw [time_affine l r p v k s w,time_affine l r p v k t w]
    exact add_lt_add_right (mul_lt_mul_of_pos_right lt (vertexWeight_pos hk hw)) _
  have no {min s t} (hs : s ∈ T min) (ht : t ∈ T min) (lt : s*v < t*v) : False := by
    obtain ⟨u,hu,eu,low⟩ := hs
    obtain ⟨w,hw,ew,high⟩ := ht
    cases min with
    | true => exact ((ordered lt hw).trans_eq ew).not_ge (low w hw)
    | false => exact ((ordered lt hu).trans_le (high u hu)).ne eu
  have subs (min : Bool) : (T min).Subsingleton := by
    intro s hs t ht
    rcases lt_trichotomy (s*v) (t*v) with lt | eq | gt
    · exact (no hs ht lt).elim
    · exact mul_right_cancel₀ hv eq
    · exact (no ht hs gt).elim
  let A := (subs true).finite.toFinset
  let B := (subs false).finite.toFinset
  have bound (b : Bool) : (subs b).finite.toFinset.card ≤ 1 :=
    Finset.card_le_one_iff.mpr fun hx hy ↦ subs b (by simpa using hx) (by simpa using hy)
  refine ⟨A ∪ B,(Finset.card_union_le ..).trans (add_le_add (bound true) (bound false)),?_⟩
  intro t u hu hit crit
  let q := p+t*v
  rcases extreme_of_critical (p := q) (a := k*(q-l)) (b := k*(r-q)) crit with low | high
  · exact Finset.mem_union_left _ ((subs true).finite.mem_toFinset.mpr
      ⟨u,hu,hit,fun w _ ↦ hit ▸ low (Set.mem_univ w)⟩)
  · exact Finset.mem_union_right _ ((subs false).finite.mem_toFinset.mpr
      ⟨u,hu,hit,fun w _ ↦ hit ▸ high (Set.mem_univ w)⟩)

/-- At an intersection tangent to a fixed level of the normal coordinate,
opposite incident slopes force a quadratic spatial contact. Sweeping the vertex
transversely gives exactly two intersections on one side and none on the other. -/
theorem exists_fold_of_sweptCurve {l r p v k z τ u : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hv : v ≠ 0) (slopes : (p + τ*v-l)*(r-(p + τ*v)) < 0)
    (hit : sweptCurve l r p v k (τ,u) = z)
    (tangent : AmbientIsotopy.strandDeriv (sweptCurve l r p v k) (τ,u) = 0) :
    ∃ a b : ℝ, u ∈ Ioo a b ∧ ∃ c : ℝ → ℝ, c τ = 0 ∧ ContDiffAt ℝ ∞ c τ ∧ deriv c τ ≠ 0 ∧
      ∀ᶠ t in 𝓝 τ, (0 < c t → ∀ w ∈ Icc a b, sweptCurve l r p v k (t,w) ≠ z) ∧
        (c t < 0 → ∃ m n : ℝ, a < m ∧ m < n ∧ n < b ∧
          (∀ w ∈ Icc a b, sweptCurve l r p v k (t,w) = z ↔ w = m ∨ w = n) ∧
          AmbientIsotopy.strandDeriv (sweptCurve l r p v k) (t,m) *
            AmbientIsotopy.strandDeriv (sweptCurve l r p v k) (t,n) < 0) := by
  let F := sweptCurve l r p v k
  let G := fun x : ℝ × ℝ ↦ F x - z
  have hF := smooth_sweptCurve l r p v k
  have hG : ContDiff ℝ ∞ G := hF.sub contDiff_const
  have g₁ : AmbientIsotopy.strandDeriv G = AmbientIsotopy.strandDeriv F :=
    funext fun x ↦ (((hF.comp (contDiff_prodMk_right x.1)).differentiable
      (by decide) x.2).hasDerivAt.sub_const z).deriv
  let q := p + τ*v
  let a := k*(q-l)
  let b := k*(r-q)
  have signs : (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a) := by
    rcases mul_neg_iff.mp slopes with h | h
    · exact .inr ⟨mul_neg_of_pos_of_neg hk.1 h.2,mul_pos hk.1 h.1⟩
    · exact .inl ⟨mul_neg_of_pos_of_neg hk.1 h.1,mul_pos hk.1 h.2⟩
  obtain ⟨s,hs,_,hcurv,unique⟩ := exists_unique_height_critical q signs
  have zero : deriv (curve q a b) u = 0 := tangent
  obtain rfl := unique u zero
  have reg : AmbientIsotopy.strandDeriv (AmbientIsotopy.strandDeriv G) (τ,u) ≠ 0 := by
    rw [g₁]
    exact left_ne_zero_of_mul (ne_of_gt hcurv)
  have timeEq : (fun t : ℝ ↦ G (t,u)) = fun t ↦ G (0,u) + t*(v*vertexWeight k u) := by
    funext t
    dsimp only [G,F]
    rw [time_affine l r p v k t u]
    ring
  have d := ((hG.differentiable (by decide) (τ,u)).hasFDerivAt.comp_hasDerivAt τ
    ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ u))).deriv
  have dt : fderiv ℝ G (τ,u) (1,0) = v*vertexWeight k u := by
    change deriv (fun t ↦ G (t,u)) τ = _ at d
    rw [← d,timeEq]
    simpa only [id_eq,one_mul] using
      (((hasDerivAt_id τ).mul_const (v*vertexWeight k u)).const_add (G (0,u))).deriv
  obtain ⟨a',b',hu,c,hc,sm,dc,movie⟩ := AmbientIsotopy.exists_simple_fold_interval hG
    (sub_eq_zero.mpr hit) (g₁ ▸ tangent) reg
    (dt ▸ mul_ne_zero hv (vertexWeight_pos hk (Ioo_subset_Icc_self hs)).ne')
  refine ⟨a',b',hu,c,hc,sm,dc,?_⟩
  simpa only [g₁,G,sub_ne_zero,sub_eq_zero] using movie

end

end Turaev94.RibbonGraphs.RoundedCorner
