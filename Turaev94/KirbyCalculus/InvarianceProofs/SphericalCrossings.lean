/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.GaussFlux
public import Turaev94.KirbyCalculus.InvarianceProofs.CrossingDegree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Counting inverse images of the positive viewing direction

Test an arbitrarily small neighborhood of the positive viewing pole with a
smooth planar density of positive mass. Its pullback integrates to the sum of
the sheet signs times that mass. A single test works on both end faces of a
spherical homotopy, even when the pole is singular at intermediate times.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Function MeasureTheory Real Topology Filter
open scoped ContDiff

noncomputable section

private abbrev Plane := Fin 2 → ℝ

/-- The horizontal and vertical picture coordinates, as a two-component vector. -/
def pictureCoordinates : Space →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))] i

/-- The inverse images of the positive viewing pole in a closed unit square.
The angular cut avoids this finite fiber, and the projected derivative is
nonsingular on it. -/
structure RegularPoleFiber (q : (Fin 2 → ℝ) → Space) (S : Finset (Fin 2 → ℝ)) : Prop where
  mem_iff : ∀ x, x ∈ S ↔ x ∈ Icc 0 1 ∧ q x = (0,1,0)
  interior : ∀ x ∈ S, x ∈ interior (Icc (0 : Fin 2 → ℝ) 1)
  regular : ∀ x ∈ S, (fderiv ℝ (pictureCoordinates ∘ q) x).det ≠ 0

private def bump (r x : ℝ) := expNegInvGlue (r^2 - x^2)
private def density (r : ℝ) (x : Plane) := bump r (x 0) * bump r (x 1)
private def primitive (r x : ℝ) := ∫ t in 0..x, bump r t
private def test (r : ℝ) (v : Space) : Space :=
  (smoothTransition (2*v.2.1),primitive r v.1,primitive r v.2.2)

private theorem smooth_bump (r : ℝ) : ContDiff ℝ ∞ (bump r) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem deriv_primitive (r x : ℝ) : HasDerivAt (primitive r) (bump r x) x := by
  have h := (smooth_bump r).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem smooth_test (r : ℝ) : ContDiff ℝ ∞ (test r) := by
  have hp : ContDiff ℝ ∞ (primitive r) := contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (deriv_primitive r x).differentiableAt,
      (funext fun x ↦ (deriv_primitive r x).deriv) ▸ smooth_bump r⟩
  exact (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd.fst)).prodMk
    ((hp.comp contDiff_fst).prodMk (hp.comp contDiff_snd.snd))

private theorem density_support {r : ℝ} (hr : 0 < r) :
    support (density r) ⊆ Metric.ball 0 r := by
  intro x hx
  have h := mul_ne_zero_iff.mp (show bump r (x 0) * bump r (x 1) ≠ 0 from hx)
  have bound {z : ℝ} (hz : bump r z ≠ 0) : |z| < r := by
    have hsq : z^2 < r^2 := lt_of_not_ge fun he ↦ hz (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr he))
    exact (sq_lt_sq.mp hsq).trans_eq (abs_of_pos hr)
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
  intro i
  fin_cases i
  · exact bound h.1
  · exact bound h.2

private theorem continuous_density (r : ℝ) : Continuous (density r) :=
  (((smooth_bump r).continuous).comp (continuous_apply _)).mul
    (((smooth_bump r).continuous).comp (continuous_apply _))

private theorem integral_density_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ x, density r x := by
  apply (continuous_density r).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) r)
      ((density_support hr).trans Metric.ball_subset_closedBall))
    (fun x ↦ mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) (x := 0)
  exact mul_ne_zero ((expNegInvGlue.pos_of_pos (by simpa using sq_pos_of_pos hr)).ne')
    ((expNegInvGlue.pos_of_pos (by simpa using sq_pos_of_pos hr)).ne')

private theorem det_plane (A : Plane →L[ℝ] Plane) : A.det =
    A (Pi.single 0 1) 0 * A (Pi.single 1 1) 1 - A (Pi.single 1 1) 0 * A (Pi.single 0 1) 1 := by
  change A.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)),LinearMap.toMatrix_eq_toMatrix',
    Matrix.det_fin_two]
  rfl

private def upper (q : Plane → Space) := Icc (0 : Plane) 1 ∩ {x | 1/2 ≤ (q x).2.1}

private theorem test_integral (q : Plane → Space) (hq : ContDiff ℝ ∞ q)
    (unit : ∀ x, (q x).1^2 + (q x).2.1^2 + (q x).2.2^2 = 1)
    {r : ℝ} (hr : 0 < r) (small : r ≤ 1/4) :
    projectedAreaIntegral (test r ∘ q) = ∫ x in upper q,
      (fderiv ℝ (pictureCoordinates ∘ q) x).det * density r (pictureCoordinates (q x)) := by
  let p := pictureCoordinates ∘ q
  let g (x : Plane) := (fderiv ℝ p x).det * density r (p x)
  let h (x : Plane) := smoothTransition (2*(q x).2.1) * g x
  have eq (x : Plane) (v : Plane) :
      (fderiv ℝ (test r ∘ q) x v).2 =
        (bump r (q x).1 * (fderiv ℝ q x v).1, bump r (q x).2.2 * (fderiv ℝ q x v).2.2) := by
    have d := (hq.differentiable (by simp) x).hasFDerivAt
    have a := (deriv_primitive r (q x).1).hasFDerivAt.comp x d.fst
    have b := (deriv_primitive r (q x).2.2).hasFDerivAt.comp x d.snd.snd
    have e := (((smooth_test r).comp hq).differentiable (by simp) x).hasFDerivAt.snd.unique (a.prodMk b)
    simpa [ContinuousLinearMap.comp_apply,mul_comm] using DFunLike.congr_fun e v
  have de (x) : fderiv ℝ p x = pictureCoordinates.comp (fderiv ℝ q x) :=
    (pictureCoordinates.hasFDerivAt.comp x (hq.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [projectedAreaIntegral_eq_integral]
  calc
    _ = ∫ x in Icc (0 : Plane) 1, h x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x _
      dsimp only
      simp only [eq]
      unfold h g
      rw [det_plane,de]
      change _ * ((_ * _) * (_ * _) - (_ * _) * (_ * _)) =
        _ * ((_ * _ - _ * _) * (bump r (q x).1 * bump r (q x).2.2))
      dsimp [test,pictureCoordinates]
      ring
    _ = ∫ x in upper q, h x := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inter_subset_left
      intro x hx
      have hlt : (q x).2.1 < 1/2 := lt_of_not_ge fun hy ↦ hx.2 ⟨hx.1,hy⟩
      by_cases pos : 0 < (q x).2.1
      · have zero : density r (p x) = 0 := by
          by_contra hn
          have ball := density_support hr hn
          change dist (p x) 0 < r at ball
          rw [dist_zero_right,pi_norm_lt_iff hr] at ball
          have hx' : |(q x).1| < r := ball 0
          have hz' : |(q x).2.2| < r := ball 1
          have hx₂ := sq_lt_sq.mpr (hx'.trans_eq (abs_of_pos hr).symm)
          have hz₂ := sq_lt_sq.mpr (hz'.trans_eq (abs_of_pos hr).symm)
          nlinarith [unit x,mul_self_le_mul_self hr.le small,
            mul_self_le_mul_self pos.le hlt.le]
        simp [h,g,zero]
      · simp [h,smoothTransition.zero_of_nonpos (show 2*(q x).2.1 ≤ 0 by linarith)]
    _ = _ := by
      apply setIntegral_congr_fun (measurableSet_Icc.inter ((isClosed_le continuous_const hq.continuous.snd.fst).measurableSet))
      intro x hx
      have hy : 1/2 ≤ (q x).2.1 := hx.2
      simp only [h,smoothTransition.one_of_one_le (show 1 ≤ 2*(q x).2.1 by linarith),one_mul]
      rfl

private theorem exists_test_radius (q : Plane → Space) (hq : ContDiff ℝ ∞ q)
    (unit : ∀ x, (q x).1^2 + (q x).2.1^2 + (q x).2.2^2 = 1)
    (S : Finset Plane) (fiber : RegularPoleFiber q S) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, 0 < r → r ≤ R →
      projectedAreaIntegral (test r ∘ q) =
        (∑ x ∈ S, if 0 < (fderiv ℝ (pictureCoordinates ∘ q) x).det then (1 : ℝ) else -1) *
          ∫ y, density r y := by
  let p := pictureCoordinates ∘ q
  have hK : IsCompact (upper q) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hq.continuous.snd.fst)
  have roots (x) : x ∈ S ↔ x ∈ upper q ∧ p x = 0 := by
    rw [fiber.mem_iff]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨⟨hx,?_⟩,?_⟩
      · change 1/2 ≤ (q x).2.1
        rw [h]
        norm_num
      · funext j
        fin_cases j <;> simp [p,h,pictureCoordinates]
    · rintro ⟨⟨hx,hy⟩,he⟩
      have ha : (q x).1 = 0 := congrFun he 0
      have hb : (q x).2.2 = 0 := congrFun he 1
      have hc : (q x).2.1 = 1 := by
        change 1/2 ≤ (q x).2.1 at hy
        nlinarith [unit x,ha,hb]
      exact ⟨hx,Prod.ext ha (Prod.ext hc hb)⟩
  have reg (x) (hx : x ∈ S) : x ∈ interior (upper q) ∧ (fderiv ℝ p x).det ≠ 0 := by
    refine ⟨?_,fiber.regular x hx⟩
    rw [upper,interior_inter]
    have h : 1/2 < (q x).2.1 := by rw [((fiber.mem_iff x).mp hx).2]; norm_num
    exact ⟨fiber.interior x hx,mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((isOpen_lt continuous_const hq.continuous.snd.fst).mem_nhds h)
        fun _ hy ↦ le_of_lt hy)⟩
  obtain ⟨V,hV,H⟩ := exists_nhds_signed_crossing_integral p (pictureCoordinates.contDiff.comp hq)
    hK S roots reg
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨min δ (1/4),lt_min hδ (by norm_num),fun r hr h ↦ ?_⟩
  rw [test_integral q hq unit hr (h.trans (min_le_right ..))]
  exact H _ (continuous_density r) ((density_support hr).trans
    ((Metric.ball_subset_ball (h.trans (min_le_left ..))).trans sub))

private theorem smooth_face (t : ℝ) :
    ContDiff ℝ ∞ (Fin.cons (α := fun _ : Fin 3 ↦ ℝ) t : Plane → (Fin 3 → ℝ)) := by
  apply contDiff_pi.mpr
  intro i
  exact Fin.cases contDiff_const (fun j ↦ contDiff_apply ℝ _ j) i

/-- Signed regular fibers at the two ends of a smooth periodic spherical
homotopy have equal counts. Only the end times require transverse crossings.
The determinant uses the horizontal and vertical picture coordinates. -/
theorem RegularPoleFiber.signed_sum_eq_of_homotopy
    {q₀ q₁ : (Fin 2 → ℝ) → Space} {S₀ S₁ : Finset (Fin 2 → ℝ)}
    (h₀ : RegularPoleFiber q₀ S₀) (h₁ : RegularPoleFiber q₁ S₁)
    (q : (Fin 3 → ℝ) → Space) (hq : ContDiff ℝ ∞ q)
    (unit : ∀ x, (q x).1^2 + (q x).2.1^2 + (q x).2.2^2 = 1)
    (period : ∀ (i : Fin 2) x, q (x + Pi.single i.succ 1) = q x)
    (first : q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (0 : ℝ) = q₀)
    (last : q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (1 : ℝ) = q₁) :
    (∑ x ∈ S₁, if 0 < (fderiv ℝ (pictureCoordinates ∘ q₁) x).det then (1 : ℤ) else -1) =
      ∑ x ∈ S₀, if 0 < (fderiv ℝ (pictureCoordinates ∘ q₀) x).det then 1 else -1 := by
  subst q₀ q₁
  obtain ⟨R₀,pos₀,ev₀⟩ := exists_test_radius _ (hq.comp (smooth_face 0)) (fun x ↦ unit _) S₀ h₀
  obtain ⟨R₁,pos₁,ev₁⟩ := exists_test_radius _ (hq.comp (smooth_face 1)) (fun x ↦ unit _) S₁ h₁
  let r := min R₀ R₁
  have pos : 0 < r := lt_min pos₀ pos₁
  have h := projectedAreaIntegral_comp_eq_of_spherical_homotopy q hq unit period _ (smooth_test r)
  rw [ev₀ r pos (min_le_left ..),ev₁ r pos (min_le_right ..)] at h
  have sum := mul_right_cancel₀ (integral_density_pos pos).ne' h
  exact_mod_cast sum


end
end Turaev94.KirbyCalculus
