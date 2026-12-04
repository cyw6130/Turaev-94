/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.HeightBirthDeath
public import Turaev94.RibbonGraphs.Completeness.MorseDegeneracies
public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Simple tangencies of two projected branches in height coordinates

An ambient horizontal shear moves the front branch by an affine function of height
and fixes the back branch on a depth-separated chart. Almost every small shear
gives finitely many tangencies on compact subcharts. Across each tangency, two
projected double points with opposite slope differences appear or disappear.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CrossingFold

open Set Filter LateralPlacement AmbientIsotopy MeasureTheory
open scoped ContDiff Topology

noncomputable section

/-- Horizontal displacement supported away from the boundary planes and endpoint times. -/
def offset (d lo hi : ℝ) (a : ℝ × ℝ) (t y z : ℝ) : ℝ :=
  profile d t * profile d z * Real.smoothTransition ((hi-y)/(hi-lo)) * (a.1 + a.2*z)

/-- Shear the front depth range in the picture abscissa, keeping height and depth fixed. -/
def shear (d lo hi : ℝ) (hd : 0 < d) (a : ℝ × ℝ) : AmbientIsotopy where
  forward q := (q.2.1 + offset d lo hi a q.1 q.2.2.1 q.2.2.2, q.2.2)
  backward q := (q.2.1 - offset d lo hi a q.1 q.2.2.1 q.2.2.2, q.2.2)
  smooth := by unfold offset profile; fun_prop
  smooth_inv := by unfold offset profile; fun_prop
  maps_slab _ _ _ h := h
  inv_maps_slab _ _ _ h := h
  left_inv _ _ _ _ := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv _ _ _ _ := Prod.ext (sub_add_cancel ..) rfl
  start p _ := Prod.ext (by simp [offset, profile_lower hd (show 0 ≤ d/2 by positivity)]) rfl
  fixed _ _ p h := Prod.ext (by
    rcases h with h | h <;> simp [offset, h, profile_lower hd (show 0 ≤ d/2 by positivity),
      profile_upper hd (show 1-d/2 ≤ 1 by linarith)]) rfl

theorem shear_endpoint (d lo hi hd a) : (shear d lo hi hd a).endpoint = id := by
  funext p
  exact Prod.ext (by simp [shear, AmbientIsotopy.endpoint, offset,
    profile_upper hd (show 1-d/2 ≤ 1 by linarith)]) rfl

/-- The ambient point on a height chart whose coordinates give abscissa and depth. -/
def chartPoint (P : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : Space := ((P x).1, (P x).2, x.2)

/-- Horizontal separation measured after the ambient isotopy at the indicated time and height. -/
def separation (J : AmbientIsotopy) (P Q : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  (J.forward (x.1, chartPoint P x)).1 - (J.forward (x.1, chartPoint Q x)).1

theorem picture_eq_iff (d lo hi hd a) (P Q) (x : ℝ × ℝ) :
    let J := shear d lo hi hd a
    picture (J.forward (x.1, chartPoint P x)) = picture (J.forward (x.1, chartPoint Q x)) ↔
      separation J P Q x = 0 := by
  dsimp [picture, shear, chartPoint, separation]
  simp only [Prod.mk.injEq, and_true, sub_eq_zero]

private theorem contDiff_separation (J : AmbientIsotopy) {P Q : ℝ × ℝ → ℝ × ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (separation J P Q) := by
  unfold separation chartPoint
  exact (J.smooth.comp (contDiff_fst.prodMk (hP.fst.prodMk (hP.snd.prodMk contDiff_snd)))).fst.sub
    (J.smooth.comp (contDiff_fst.prodMk (hQ.fst.prodMk (hQ.snd.prodMk contDiff_snd)))).fst

/-- In the height parametrization the separation derivative is exactly the
difference of the two slopes used by `LocalFeature.read`. -/
theorem strandDeriv_separation (d lo hi hd a) {P Q : ℝ × ℝ → ℝ × ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (x : ℝ × ℝ) :
    let J := shear d lo hi hd a
    let tangent (R : ℝ × ℝ → ℝ × ℝ) := deriv (fun z ↦ picture (J.forward (x.1,chartPoint R (x.1,z)))) x.2
    strandDeriv (separation J P Q) x = (tangent P).1 / (tangent P).2 - (tangent Q).1 / (tangent Q).2 := by
  let J := shear d lo hi hd a
  let X (R : ℝ × ℝ → ℝ × ℝ) (z : ℝ) := (J.forward (x.1,chartPoint R (x.1,z))).1
  have diff (R : ℝ × ℝ → ℝ × ℝ) (h : ContDiff ℝ ∞ R) : DifferentiableAt ℝ (X R) x.2 := by
    have point := h.fst.prodMk (h.snd.prodMk contDiff_snd)
    exact ((J.smooth.comp (contDiff_fst.prodMk point)).fst.comp (contDiff_prodMk_right x.1)).differentiable (by decide) _
  have tang (R : ℝ × ℝ → ℝ × ℝ) (h : ContDiff ℝ ∞ R) :
      deriv (fun z ↦ picture (J.forward (x.1, chartPoint R (x.1,z)))) x.2 = (deriv (X R) x.2,1) :=
    (((diff R h).hasDerivAt).prodMk (hasDerivAt_id x.2)).deriv
  change deriv (fun z ↦ X P z - X Q z) x.2 = _
  rw [deriv_fun_sub (diff P hP) (diff Q hQ)]
  dsimp only
  rw [tang P hP, tang Q hQ, div_one, div_one]

private theorem separation_on_chart {d lo hi : ℝ} (hd : 0 < d) (hsep : lo < hi) (a : ℝ × ℝ)
    (P Q : ℝ × ℝ → ℝ × ℝ) {x : ℝ × ℝ} (ht : x.1 ∈ Icc d (1-d)) (hz : x.2 ∈ Icc d (1-d))
    (hp : (P x).2 ≤ lo) (hq : hi ≤ (Q x).2) :
    separation (shear d lo hi hd a) P Q x = ((P x).1 - (Q x).1) + a.1 + a.2*x.2 := by
  have front := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hsep)).mpr (by linarith : 1*(hi-lo) ≤ hi-(P x).2))
  have back := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_nonneg.mpr hsep.le))
  simp only [separation, shear, chartPoint, offset, profile_middle hd ht.1 ht.2,
    profile_middle hd hz.1 hz.2, front, back, one_mul, zero_mul, add_zero]
  ring

/-- One arbitrarily small pair of shear coefficients resolves all tangencies in a
countable collection of height charts using the same two depth ranges. At a singular
time the zero set of the actual horizontal separation changes from empty to precisely
two regular crossings in a height interval, with opposite signs of the slope difference. -/
theorem exists_shear_simple_tangencies {ι : Type*} [Countable ι] (P Q : ι → ℝ × ℝ → ℝ × ℝ)
    (hP : ∀ i, ContDiff ℝ ∞ (P i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    {U : ι → Set (ℝ × ℝ)} (hU : ∀ i, IsOpen (U i))
    {d lo hi ε : ℝ} (hd : 0 < d) (hsep : lo < hi) (hε : 0 < ε)
    (charts : ∀ i, ∀ x ∈ U i, x.1 ∈ Icc d (1-d) ∧ x.2 ∈ Icc d (1-d) ∧
      (P i x).2 ≤ lo ∧ hi ≤ (Q i x).2) :
    ∃ a : ℝ × ℝ, ‖a‖ < ε ∧
      let J := shear d lo hi hd a
      J.endpoint = id ∧ ∀ i,
        let F := separation J (P i) (Q i)
        let S := {x : ℝ × ℝ | F x = 0 ∧ strandDeriv F x = 0}
        (∀ K ⊆ U i, IsCompact K → (K ∩ S).Finite) ∧
        ∀ x ∈ U i ∩ S, ∃ l r : ℝ, x.2 ∈ Ioo l r ∧ ∃ c : ℝ → ℝ,
          c x.1 = 0 ∧ ContDiffAt ℝ ∞ c x.1 ∧ deriv c x.1 ≠ 0 ∧
          ∀ᶠ t in 𝓝 x.1, (0 < c t → ∀ z ∈ Icc l r, F (t,z) ≠ 0) ∧
            (c t < 0 → ∃ p q : ℝ, l < p ∧ p < q ∧ q < r ∧
              (∀ z ∈ Icc l r, F (t,z) = 0 ↔ z = p ∨ z = q) ∧
              strandDeriv F (t,p) * strandDeriv F (t,q) < 0) := by
  let V (i : ι) (x : ℝ × ℝ) := (P i x).1 - (Q i x).1
  have hV (i) : ContDiff ℝ ∞ (V i) := (hP i).fst.sub (hQ i).fst
  obtain ⟨a, small, hall⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure (ℝ × ℝ)) 0 hε).ne'
    (ae_restrict_of_ae (ae_all_iff.mpr fun i ↦ ae_affine_simple_folds (hV i)))
  refine ⟨a, by simpa only [Metric.mem_ball, dist_zero_right] using small,
    shear_endpoint .., fun i ↦ ?_⟩
  obtain ⟨hfold, hfin⟩ := hall i
  let F := separation (shear d lo hi hd a) (P i) (Q i)
  let B (x : ℝ × ℝ) := V i x + a.1 + a.2*x.2
  have he : EqOn F B (U i) := by
    intro x hx
    obtain ⟨ht, hz, hp, hq⟩ := charts i x hx
    exact separation_on_chart hd hsep a (P i) (Q i) ht hz hp hq
  have db : strandDeriv B = fun x ↦ strandDeriv (V i) x + a.2 := by
    funext x
    have hv := (((hV i).comp (contDiff_prodMk_right x.1)).differentiable (by decide) x.2).hasDerivAt
    exact ((hv.add_const a.1).add ((hasDerivAt_id x.2).const_mul a.2)).deriv.trans (by simp only [mul_one]; rfl)
  have de := strandDeriv_eqOn (hU i) he
  rw [db] at de
  have toAffine {x} (hx : x ∈ U i) (hf : F x = 0) (hs : strandDeriv F x = 0) :=
    And.intro ((he hx).symm.trans hf) ((de hx).symm.trans hs)
  constructor
  · intro K hsub hK
    exact (hfin K hK).subset fun x hx ↦ ⟨hx.1, toAffine (hsub hx.1) hx.2.1 hx.2.2⟩
  · rintro x ⟨hx, hf, hs⟩
    obtain ⟨ht, hu⟩ := hfold x (toAffine hx hf hs)
    apply exists_simple_fold_interval (contDiff_separation _ (hP i) (hQ i)) hf hs
    · have e := strandDeriv_eqOn (hU i) de hx
      exact e.trans_ne (by simpa only [strandDeriv, deriv_add_const] using hu)
    · have eq : F =ᶠ[𝓝 x] B := Filter.mem_of_superset ((hU i).mem_nhds hx) fun _ h ↦ he h
      rw [show fderiv ℝ F x = fderiv ℝ B x from eq.fderiv_eq]
      have der := (((hV i).differentiable (by decide) x).hasFDerivAt.add_const a.1).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul a.2)
      change fderiv ℝ (fun y ↦ V i y + a.1 + a.2 * y.2) x (1,0) ≠ 0
      erw [der.fderiv]
      simpa using ht

end

end Turaev94.RibbonGraphs.CrossingFold
