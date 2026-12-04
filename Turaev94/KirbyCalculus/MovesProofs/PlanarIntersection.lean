/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Signed zeros on a periodic parameter square

The signed count of regular preimages of the origin vanishes for a doubly
periodic plane map. Integrate a product of two bumps over the local inverse
sheets. Green's formula computes the same integral from opposite edges of
the square, whose contributions cancel by periodicity.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.PlanarIntersection

open Set Function Filter MeasureTheory Topology Real
open scoped ContDiff

noncomputable section

private abbrev Plane := Fin 2 → ℝ

private theorem exists_regular_sheet {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ ∞ f)
    (a : Fin n → ℝ) (ha : (fderiv ℝ f a).det ≠ 0) :
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ a ∈ U ∧ InjOn f U ∧
      ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) := by
  let e := (LinearMap.equivOfIsUnitDet (f := (fderiv ℝ f a).toLinearMap)
    (isUnit_iff_ne_zero.mpr ha)).toContinuousLinearEquiv
  have he : (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ f a := by
    ext v j
    exact congrArg (· j) (LinearMap.equivOfIsUnitDet_apply (f := (fderiv ℝ f a).toLinearMap) _ v)
  have d := hf.contDiffAt (x := a) |>.hasStrictFDerivAt_fderiv (by simp)
  rw [← he] at d
  let h := d.toOpenPartialHomeomorph f
  exact ⟨h.source,h.open_source,d.mem_toOpenPartialHomeomorph_source,h.injOn,
    fun W sub op ↦ h.isOpen_image_of_subset_source op sub⟩

/-- Integration over a compact collection of regular sheets counts the sheets
with their local orientation signs. One target neighborhood works for every
continuous weight supported there, including at a regular value with empty fiber. -/
private theorem exists_nhds_signed_crossing_integral {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : ContDiff ℝ ∞ f) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (S : Finset (Fin n → ℝ)) (roots : ∀ x, x ∈ S ↔ x ∈ K ∧ f x = 0)
    (regular : ∀ x ∈ S, x ∈ interior K ∧ (fderiv ℝ f x).det ≠ 0) :
    ∃ V ∈ 𝓝 (0 : Fin n → ℝ), ∀ b : (Fin n → ℝ) → ℝ, Continuous b → support b ⊆ V →
      (∫ x in K, (fderiv ℝ f x).det * b (f x)) =
        (∑ x ∈ S, if 0 < (fderiv ℝ f x).det then (1 : ℝ) else -1) * ∫ y, b y := by
  classical
  let det (x : Fin n → ℝ) := (fderiv ℝ f x).det
  have cont : Continuous det := ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))
  obtain ⟨N,hN,sep⟩ := S.finite_toSet.t2_separation
  choose U op mem inj image using fun a : S ↦ exists_regular_sheet f hf a (regular a a.property).2
  let W (a : S) := ((U a ∩ N a) ∩ interior K) ∩ {x | 0 < det a * det x}
  have openW (a) : IsOpen (W a) := ((op a |>.inter (hN a).2).inter isOpen_interior).inter
    (isOpen_lt continuous_const (continuous_const.mul cont))
  have memW (a : S) : a.val ∈ W a :=
    ⟨⟨⟨mem a,(hN a).1⟩,(regular _ a.property).1⟩,mul_self_pos.mpr (regular _ a.property).2⟩
  have inU (a : S) : W a ⊆ U a := fun _ hx ↦ hx.1.1.1
  have inK (a : S) : W a ⊆ K := fun _ hx ↦ interior_subset hx.1.2
  have disj : Pairwise (Disjoint on W) := fun a b hab ↦
    (sep a.property b.property (fun h ↦ hab (Subtype.ext h))).mono
      (fun _ hx ↦ hx.1.1.2) (fun _ hx ↦ hx.1.1.2)
  let bad := f '' (K \ ⋃ a, W a)
  have closed : IsClosed bad := ((hK.diff (isOpen_iUnion openW)).image hf.continuous).isClosed
  have good : (0 : Fin n → ℝ) ∉ bad := by
    rintro ⟨x,⟨hx,hn⟩,he⟩
    exact hn (mem_iUnion.mpr ⟨⟨x,(roots x).mpr ⟨hx,he⟩⟩,memW _⟩)
  let V := badᶜ ∩ ⋂ a, f '' W a
  have openV : IsOpen V := closed.isOpen_compl.inter
    (isOpen_iInter_of_finite fun a ↦ image a (W a) (inU a) (openW a))
  have zeroV : (0 : Fin n → ℝ) ∈ V := ⟨good,mem_iInter.mpr fun a ↦
    ⟨a,memW a,((roots a).mp a.property).2⟩⟩
  refine ⟨V,openV.mem_nhds zeroV,fun b hb hV ↦ ?_⟩
  let integrand (x : Fin n → ℝ) := det x * b (f x)
  have intK : IntegrableOn integrand K := (cont.mul (hb.comp hf.continuous)).continuousOn.integrableOn_compact hK
  have eq (a : S) : (∫ x in W a, integrand x) =
      (if 0 < det a then (1 : ℝ) else -1) * ∫ y, b y := by
    have full : (∫ y in f '' W a, b y) = ∫ y, b y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        by_contra hn
        exact hy (mem_iInter.mp (hV hn).2 a)
    have var := integral_image_eq_integral_abs_det_fderiv_smul volume (openW a).measurableSet
      (fun x _ ↦ (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      ((inj a).mono (inU a)) b
    rw [full] at var
    rw [var,← integral_const_mul]
    apply setIntegral_congr_fun (openW a).measurableSet
    intro x hx
    have hp : 0 < det a * det x := hx.2
    change det x * _ = (if 0 < det a then (1 : ℝ) else -1) * (|det x| * _)
    rcases mul_pos_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [h₁,abs_of_pos h₂]
    · simp [h₁.not_gt,abs_of_neg h₂]
  calc
    _ = ∫ x in ⋃ a, W a, integrand x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.isClosed.measurableSet (iUnion_subset inK)
        fun x hx ↦ by
          have nz : b (f x) = 0 := by
            by_contra h
            exact (hV h).1 ⟨x,hx,rfl⟩
          simp [integrand,nz]
    _ = ∑ a : S, ∫ x in W a, integrand x :=
      integral_iUnion_fintype (fun a ↦ (openW a).measurableSet) disj (fun a ↦ intK.mono_set (inK a))
    _ = _ := by
      simp only [eq,← Finset.sum_mul,← Finset.attach_eq_univ]
      exact congrArg (· * ∫ y, b y) (Finset.sum_attach S (fun x ↦ if 0 < det x then (1 : ℝ) else -1))

private def bump (r x : ℝ) := expNegInvGlue (r^2 - x^2)
private def density (r : ℝ) (x : Plane) := bump r (x 0) * bump r (x 1)
private def primitive (r x : ℝ) := ∫ t in 0..x, bump r t
private theorem smooth_bump (r : ℝ) : ContDiff ℝ ∞ (bump r) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem deriv_primitive (r x : ℝ) : HasDerivAt (primitive r) (bump r x) x := by
  have h := (smooth_bump r).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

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

private abbrev axis (i : Fin 2) : Plane := Pi.single i 1

private def coordinateDeriv (f : Plane → ℝ) (i : Fin 2) (x : Plane) := fderiv ℝ f x (axis i)

private theorem smooth_partial {f : Plane → ℝ} (h : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (coordinateDeriv f i) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem partial_comm {f : Plane → ℝ} (h : ContDiff ℝ ∞ f) (i j : Fin 2) (x : Plane) :
    coordinateDeriv (coordinateDeriv f i) j x = coordinateDeriv (coordinateDeriv f j) i x := by
  have d := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have comm (k l : Fin 2) : coordinateDeriv (coordinateDeriv f k) l x =
      fderiv ℝ (fderiv ℝ f) x (axis l) (axis k) := by
    unfold coordinateDeriv
    rw [fderiv_clm_apply d (differentiableAt_const (axis k))]
    simp
  rw [comm,comm]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private theorem integral_jacobian_density (f : Plane → Plane) (hf : ContDiff ℝ ∞ f)
    (a T r : ℝ) (hT : 0 < T) (period : ∀ i x, f (x + Pi.single i T) = f x) :
    (∫ x in Icc (fun _ ↦ a) (fun _ ↦ a+T), (fderiv ℝ f x).det * density r (f x)) = 0 := by
  let coord (i : Fin 2) (x : Plane) := f x i
  have hcoord i : ContDiff ℝ ∞ (coord i) := (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i).comp hf
  have hprim : ContDiff ℝ ∞ (primitive r) := contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (deriv_primitive r x).differentiableAt,
      (funext fun x ↦ (deriv_primitive r x).deriv) ▸ smooth_bump r⟩
  let q (i : Fin 2) := primitive r ∘ coord i
  have hq i : ContDiff ℝ ∞ (q i) := hprim.comp (hcoord i)
  let E : Fin 2 → Plane → ℝ := ![q 0 * coordinateDeriv (q 1) 1, -(q 0 * coordinateDeriv (q 1) 0)]
  have hE (i : Fin 2) : ContDiff ℝ ∞ (E i) := by
    fin_cases i
    · exact (hq 0).mul (smooth_partial (hq 1) 1)
    · exact ((hq 0).mul (smooth_partial (hq 1) 0)).neg
  have derivQ (i j : Fin 2) (x : Plane) :
      coordinateDeriv (q i) j x = bump r (f x i) * fderiv ℝ f x (axis j) i := by
    have d := (deriv_primitive r (f x i)).comp_hasFDerivAt x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp x
        (hf.differentiable (by simp) x).hasFDerivAt)
    exact DFunLike.congr_fun d.fderiv (axis j)
  have div (x : Plane) : ∑ i, coordinateDeriv (E i) i x = (fderiv ℝ f x).det * density r (f x) := by
    have p (i j : Fin 2) : coordinateDeriv (q 0 * coordinateDeriv (q 1) i) j x =
        q 0 x * coordinateDeriv (coordinateDeriv (q 1) i) j x + coordinateDeriv (q 1) i x * coordinateDeriv (q 0) j x := by
      unfold coordinateDeriv
      rw [fderiv_mul]
      · rfl
      · exact (hq 0).differentiable (by simp) _
      · exact (smooth_partial (hq 1) i).differentiable (by simp) _
    rw [Fin.sum_univ_two]
    change coordinateDeriv (q 0 * coordinateDeriv (q 1) 1) 0 x + coordinateDeriv (-(q 0 * coordinateDeriv (q 1) 0)) 1 x = _
    have neg : coordinateDeriv (-(q 0 * coordinateDeriv (q 1) 0)) 1 x = -coordinateDeriv (q 0 * coordinateDeriv (q 1) 0) 1 x := by
      unfold coordinateDeriv
      rw [fderiv_neg]
      rfl
    rw [neg,p,p,partial_comm (hq 1) 1 0,det_plane]
    simp only [derivQ,density,axis]
    ring
  let lo : Plane := fun _ ↦ a
  let hi : Plane := fun _ ↦ a + T
  have edge (i : Fin 2) (x : Fin 1 → ℝ) :
      E i (i.insertNth (a+T) x) = E i (i.insertNth a x) := by
    have shift : i.insertNth (a+T) x = (i.insertNth a x + Pi.single i T : Plane) := by
      ext j
      refine i.succAboveCases ?_ (fun k ↦ ?_) j <;> simp [Fin.succAbove_ne]
    have per (j : Fin 2) (y : Plane) : q j (y + Pi.single i T) = q j y :=
      congrArg (fun z : Plane ↦ primitive r (z j)) (period i y)
    have dp (j : Fin 2) (y : Plane) : coordinateDeriv (q 1) j (y + Pi.single i T) = coordinateDeriv (q 1) j y := by
      unfold coordinateDeriv
      rw [← fderiv_comp_add_right,funext (per 1)]
    rw [shift]
    fin_cases i
    · exact congrArg₂ (· * ·) (per 0 _) (dp 1 _)
    · exact congrArg Neg.neg (congrArg₂ (· * ·) (per 0 _) (dp 0 _))
  have flux := integral_divergence_of_hasFDerivAt_off_countable' lo hi (fun _ ↦ (le_add_of_nonneg_right hT.le))
    E (fun i ↦ fderiv ℝ (E i)) ∅ countable_empty (fun i ↦ (hE i).continuous.continuousOn)
    (fun x _ i ↦ ((hE i).differentiable (by simp) x).hasFDerivAt)
    ((continuous_finsetSum _ (fun i _ ↦ (smooth_partial (hE i) i).continuous)).continuousOn.integrableOn_compact isCompact_Icc)
  change (∫ x in Icc lo hi, ∑ i, coordinateDeriv (E i) i x) =
    ∑ i : Fin 2, ((∫ x in _, E i (i.insertNth (a+T) x)) - ∫ x in _, E i (i.insertNth a x)) at flux
  simp only [div,edge,sub_self,Finset.sum_const_zero] at flux
  exact flux

/-- The signed regular fiber of a smooth doubly periodic plane map has total
multiplicity zero on any period square whose boundary misses that fiber. -/
theorem sum_sign_det_eq_zero (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (hf : ContDiff ℝ ∞ f)
    (a T : ℝ) (hT : 0 < T) (period : ∀ i x, f (x + Pi.single i T) = f x)
    (S : Finset (Fin 2 → ℝ))
    (roots : ∀ x, x ∈ S ↔ x ∈ Icc (fun _ ↦ a) (fun _ ↦ a + T) ∧ f x = 0)
    (regular : ∀ x ∈ S, x ∈ interior (Icc (fun _ ↦ a) (fun _ ↦ a + T)) ∧ (fderiv ℝ f x).det ≠ 0) :
    (∑ x ∈ S, if 0 < (fderiv ℝ f x).det then (1 : ℤ) else -1) = 0 := by
  obtain ⟨V,hV,localize⟩ := exists_nhds_signed_crossing_integral f hf isCompact_Icc S roots regular
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp hV
  have count := localize (density r) (continuous_density r) ((density_support hr).trans ball)
  have flux := integral_jacobian_density f hf a T r hT period
  have zero := (mul_eq_zero.mp (count.symm.trans flux)).resolve_right (integral_density_pos hr).ne'
  exact_mod_cast zero

end
end Turaev94.KirbyCalculus.PlanarIntersection
