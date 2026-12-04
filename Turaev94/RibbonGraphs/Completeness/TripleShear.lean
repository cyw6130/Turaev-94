/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CrossingFolds
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Isolating triple crossings by a relative ambient shear

On three depth-separated height charts two horizontal shears shift the two
successive abscissa differences independently. A common small slope makes
the exceptional slope-level sets null. Regular values of the two differences
outside the images of those sets give isolated triple crossings with three
distinct tangents. One perturbation works on countably many charts sharing
the depth windows, fixes both endpoint times and preserves all heights.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CrossingFold

open Set Filter AmbientIsotopy MeasureTheory LateralPlacement
open scoped ContDiff Topology

noncomputable section

private theorem ae_null_level {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∀ᵐ k : ℝ, volume {x | g x = k} = 0 := by
  have hc := Measure.countable_meas_level_set_pos (μ := volume) hg.measurable
  filter_upwards [compl_mem_ae_iff.mpr (hc.measure_zero volume)] with k hk
  exact nonpos_iff_eq_zero.mp (not_lt.mp hk)

private theorem avoid_level_image {B : ℝ × ℝ → ℝ × ℝ} (hb : ContDiff ℝ ∞ B)
    {g : ℝ × ℝ → ℝ} {k : ℝ} (h : volume {x | g x = k} = 0) :
    ∀ᵐ a : ℝ × ℝ, ∀ x, B x = a → g x ≠ k := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hb.differentiable (by decide)).differentiableOn h
  filter_upwards [compl_mem_ae_iff.mpr hn] with a ha x he hk
  exact ha ⟨x, hk, he⟩

private def coefficients (V W : ℝ × ℝ → ℝ) (k : ℝ) (x : ℝ × ℝ) :=
  (V x + k*x.2, W x + k*x.2)

private theorem regular_parameters {ι : Type*} [Countable ι] (V W : ι → ℝ × ℝ → ℝ)
    (hv : ∀ i, ContDiff ℝ ∞ (V i)) (hw : ∀ i, ContDiff ℝ ∞ (W i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, ‖k‖ < ε ∧ ∃ a : ℝ × ℝ, ‖a‖ < ε ∧ ∀ i x, coefficients (V i) (W i) k x = a →
      Function.Injective (fderiv ℝ (coefficients (V i) (W i) k) x) ∧
      strandDeriv (V i) x + k ≠ 0 ∧ strandDeriv (W i) x + k ≠ 0 ∧
      strandDeriv (V i) x + strandDeriv (W i) x + 2*k ≠ 0 := by
  let v (i : ι) := strandDeriv (V i)
  let w (i : ι) := strandDeriv (W i)
  have hk (i) := (ae_null_level (contDiff_strandDeriv (hv i)).continuous.neg).and
    ((ae_null_level (contDiff_strandDeriv (hw i)).continuous.neg).and
      (ae_null_level (((contDiff_strandDeriv (hv i)).continuous.add
        (contDiff_strandDeriv (hw i)).continuous).neg.div_const 2)))
  obtain ⟨k, small, good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure ℝ) 0 hε).ne'
    (ae_restrict_of_ae (ae_all_iff.mpr hk))
  let B (i) := coefficients (V i) (W i) k
  have hB (i) : ContDiff ℝ ∞ (B i) :=
    ((hv i).add (contDiff_const.mul contDiff_snd)).prodMk ((hw i).add (contDiff_const.mul contDiff_snd))
  have h (i) := (ae_regular_fiber ((hB i).differentiable (by decide))).and
    ((avoid_level_image (hB i) (good i).1).and
    ((avoid_level_image (hB i) (good i).2.1).and (avoid_level_image (hB i) (good i).2.2)))
  obtain ⟨a, sml, cond⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure (ℝ × ℝ)) 0 hε).ne'
    (ae_restrict_of_ae (ae_all_iff.mpr h))
  refine ⟨k, by simpa only [Metric.mem_ball, dist_zero_right] using small, a,
    by simpa only [Metric.mem_ball, dist_zero_right] using sml, ?_⟩
  intro i x he
  obtain ⟨reg, h₁, h₂, h₃⟩ := cond i
  have h₁' : -v i x ≠ k := h₁ x he
  have h₂' : -w i x ≠ k := h₂ x he
  have h₃' : -(v i x + w i x)/2 ≠ k := h₃ x he
  change _ ∧ v i x + k ≠ 0 ∧ w i x + k ≠ 0 ∧ v i x + w i x + 2*k ≠ 0
  exact ⟨reg x he, fun e ↦ h₁' (by linarith only [e]), fun e ↦ h₂' (by linarith only [e]),
    fun e ↦ h₃' (by linarith only [e])⟩

private theorem at_front {d lo hi t y z : ℝ} (hd : 0 < d) (h : lo < hi) (a : ℝ × ℝ)
    (ht : t ∈ Icc d (1-d)) (hz : z ∈ Icc d (1-d)) (hy : y ≤ lo) :
    offset d lo hi a t y z = a.1 + a.2*z := by
  have e := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith : 1*(hi-lo) ≤ hi-y))
  simp only [offset, profile_middle hd ht.1 ht.2, profile_middle hd hz.1 hz.2, e, one_mul]

private theorem at_back {d lo hi t y z : ℝ} (h : lo < hi) (a : ℝ × ℝ) (hy : hi ≤ y) :
    offset d lo hi a t y z = 0 := by
  have e := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr h.le))
  simp [offset, e]

/-- Perturb three successive depth ranges in two overlapping front half-spaces. -/
def tripleShear (d lo hi lo' hi' : ℝ) (hd : 0 < d) (k : ℝ) (a : ℝ × ℝ) : AmbientIsotopy :=
  (shear d lo hi hd (-a.1,k)).trans (shear d lo' hi' hd (-a.2,k))

private theorem pair_separations {d lo hi lo' hi' : ℝ} (hd : 0 < d) (h : lo < hi)
    (ord : hi ≤ lo') (h' : lo' < hi') (k : ℝ) (a : ℝ × ℝ) (P Q R : ℝ × ℝ → ℝ × ℝ)
    {x : ℝ × ℝ} (ht : x.1 ∈ Icc d (1-d)) (hz : x.2 ∈ Icc d (1-d))
    (p : (P x).2 ≤ lo) (q : (Q x).2 ∈ Icc hi lo') (r : hi' ≤ (R x).2) :
    let J := tripleShear d lo hi lo' hi' hd k a
    (separation J P Q x, separation J Q R x) =
      coefficients (fun u ↦ (P u).1 - (Q u).1) (fun u ↦ (Q u).1 - (R u).1) k x - a := by
  let X (v : ℝ × ℝ) := v.1 + offset d lo hi (-a.1,k) x.1 v.2 x.2 +
    offset d lo' hi' (-a.2,k) x.1 v.2 x.2
  change (X (P x) - X (Q x), X (Q x) - X (R x)) = _
  simp only [X, coefficients,
    at_front hd h _ ht hz p, at_front hd h' _ ht hz (p.trans (h.le.trans ord)),
    at_back h _ q.1, at_front hd h' _ ht hz q.2, at_back h _ (ord.trans (h'.le.trans r)),
    at_back h' _ r]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- A single relative perturbation produces only transverse triple crossings on
these height charts. Each pair has distinct slope at the triple crossing, the two
separation equations have independent spacetime differentials, and only finitely
many time values occur on any compact subchart. -/
theorem exists_shear_regular_triples {ι : Type*} [Countable ι] (P Q R : ι → ℝ × ℝ → ℝ × ℝ)
    (hP : ∀ i, ContDiff ℝ ∞ (P i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i)) (hR : ∀ i, ContDiff ℝ ∞ (R i))
    {U : ι → Set (ℝ × ℝ)} (hU : ∀ i, IsOpen (U i))
    {d lo hi lo' hi' ε : ℝ} (hd : 0 < d) (h : lo < hi) (ord : hi ≤ lo') (h' : lo' < hi') (hε : 0 < ε)
    (charts : ∀ i, ∀ x ∈ U i, x.1 ∈ Icc d (1-d) ∧ x.2 ∈ Icc d (1-d) ∧
      (P i x).2 ≤ lo ∧ (Q i x).2 ∈ Icc hi lo' ∧ hi' ≤ (R i x).2) :
    ∃ k : ℝ, ‖k‖ < ε ∧ ∃ a : ℝ × ℝ, ‖a‖ < ε ∧
      let J := tripleShear d lo hi lo' hi' hd k a
      J.endpoint = id ∧ ∀ i,
        let F := separation J (P i) (Q i)
        let H := separation J (Q i) (R i)
        let S := {x : ℝ × ℝ | F x = 0 ∧ H x = 0}
        (∀ x ∈ U i ∩ S, Function.Injective (fderiv ℝ (fun y ↦ (F y,H y)) x) ∧
          strandDeriv F x ≠ 0 ∧ strandDeriv H x ≠ 0 ∧ strandDeriv F x + strandDeriv H x ≠ 0) ∧
        ∀ K ⊆ U i, IsCompact K → (Prod.fst '' (K ∩ S)).Finite := by
  let V (i : ι) (x : ℝ × ℝ) := (P i x).1 - (Q i x).1
  let W (i : ι) (x : ℝ × ℝ) := (Q i x).1 - (R i x).1
  have hv (i) : ContDiff ℝ ∞ (V i) := (hP i).fst.sub (hQ i).fst
  have hw (i) : ContDiff ℝ ∞ (W i) := (hQ i).fst.sub (hR i).fst
  obtain ⟨k, hk, a, ha, regular⟩ := regular_parameters V W hv hw hε
  refine ⟨k, hk, a, ha, ?_, ?_⟩
  · change (shear d lo' hi' hd _).endpoint ∘ (shear d lo hi hd _).endpoint = _
    rw [shear_endpoint, shear_endpoint, Function.id_comp]
  · intro i
    let J := tripleShear d lo hi lo' hi' hd k a
    let F := separation J (P i) (Q i)
    let H := separation J (Q i) (R i)
    let B := coefficients (V i) (W i) k
    have hb : ContDiff ℝ ∞ B := ((hv i).add (contDiff_const.mul contDiff_snd)).prodMk
      ((hw i).add (contDiff_const.mul contDiff_snd))
    have eq : EqOn (fun x ↦ (F x,H x)) (fun x ↦ B x - a) (U i) := by
      intro x hx
      obtain ⟨ht, hz, p, q, r⟩ := charts i x hx
      exact pair_separations hd h ord h' k a _ _ _ ht hz p q r
    have fiber {x} (hx : x ∈ U i) (hf : F x = 0) (hh : H x = 0) : B x = a :=
      sub_eq_zero.mp ((eq hx).symm.trans (Prod.ext hf hh))
    constructor
    · rintro x ⟨hx, hf, hh⟩
      have e : (fun y ↦ (F y,H y)) =ᶠ[𝓝 x] (fun y ↦ B y - a) :=
        Filter.mem_of_superset ((hU i).mem_nhds hx) fun _ hy ↦ eq hy
      have de : fderiv ℝ (fun y ↦ (F y,H y)) x = fderiv ℝ B x :=
        e.fderiv_eq.trans ((hb.differentiable (by decide) x).hasFDerivAt.sub_const a).fderiv
      obtain ⟨inj, hp, hq, hr⟩ := regular i x (fiber hx hf hh)
      have slope {Y Z : ℝ × ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (u : ℝ)
          (he : EqOn Z (fun y ↦ Y y + k*y.2 - u) (U i)) :
          strandDeriv Z x = strandDeriv Y x + k := by
        rw [strandDeriv_eqOn (hU i) he hx]
        have dy := ((hY.comp (contDiff_prodMk_right x.1)).differentiable (by decide) x.2).hasDerivAt
        exact ((dy.add ((hasDerivAt_id x.2).const_mul k)).sub_const u).deriv.trans (by simp only [mul_one]; rfl)
      have left := slope (Z := F) (hv i) a.1 (fun y hy ↦ congrArg Prod.fst (eq hy))
      have right := slope (Z := H) (hw i) a.2 (fun y hy ↦ congrArg Prod.snd (eq hy))
      exact ⟨de ▸ inj, left.trans_ne hp, right.trans_ne hq, fun e ↦ hr (by rw [left,right] at e; linarith only [e])⟩
    · intro K sub compact
      apply Set.Finite.image
      exact (finite_regular_fiber hb (fun x he ↦ (regular i x he).1) compact).subset
        (fun x hx ↦ ⟨hx.1, fiber (sub hx.1) hx.2.1 hx.2.2⟩)

end

end Turaev94.RibbonGraphs.CrossingFold
