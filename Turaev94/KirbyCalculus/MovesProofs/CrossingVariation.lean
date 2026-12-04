/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection
import all Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Variation of the crossing integral across coincidences

Use time and the two periodic curve parameters as coordinates. The flux
through a time face is the depth-weighted planar Jacobian. Opposite angular
faces cancel, so a localized spatial Jacobian counts the change between
the endpoint faces, including when the two curves meet in between.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.PlanarIntersection

open Real Set Function Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

private abbrev Cube := Fin 3 → ℝ
private abbrev Square := Fin 2 → ℝ

private abbrev axis3 (i : Fin 3) : Cube := Pi.single i 1
private def part (f : Cube → ℝ) (i : Fin 3) (x : Cube) := fderiv ℝ f x (axis3 i)

private theorem smooth_part {f : Cube → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (part f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem mixed_part {f : Cube → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : Cube) :
    part (part f i) j x = part (part f j) i x := by
  have der := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have eq (i j : Fin 3) : part (part f i) j x = fderiv ℝ (fderiv ℝ f) x (axis3 j) (axis3 i) := by
    unfold part
    rw [fderiv_clm_apply der (differentiableAt_const (axis3 i))]
    simp
  rw [eq,eq]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private def minor (f g : Cube → ℝ) (i j : Fin 3) :=
  part f i * part g j - part f j * part g i

private theorem smooth_minor {f g : Cube → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : Fin 3) :
    ContDiff ℝ ∞ (minor f g i j) :=
  ((smooth_part hf i).mul (smooth_part hg j)).sub ((smooth_part hf j).mul (smooth_part hg i))

private def flux (f g h : Cube → ℝ) (i : Fin 3) := h * minor f g (i+1) (i+2)

private def triple (f g h : Cube → ℝ) (x : Cube) :=
  part h 0 x * minor f g 1 2 x + part h 1 x * minor f g 2 0 x + part h 2 x * minor f g 0 1 x

private theorem flux_div (f g h : Cube → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (x : Cube) : ∑ i, part (flux f g h i) i x = triple f g h x := by
  have pm {u v : Cube → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
      part (u*v) i x = u x * part v i x + v x * part u i x := by
    unfold part
    rw [fderiv_mul (hu.differentiable (by simp) _) (hv.differentiable (by simp) _)]
    rfl
  have ps {u v : Cube → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
      part (u-v) i x = part u i x - part v i x := by
    unfold part
    rw [fderiv_sub (hu.differentiable (by simp) _) (hv.differentiable (by simp) _)]
    rfl
  rw [Fin.sum_univ_three]
  change part (h*minor f g 1 2) 0 x + part (h*minor f g 2 0) 1 x + part (h*minor f g 0 1) 2 x = _
  have dm (i j k : Fin 3) := ps (u := part f i * part g j) (v := part f j * part g i) ((smooth_part hf i).mul (smooth_part hg j)) ((smooth_part hf j).mul (smooth_part hg i)) k
  have dn (i j k : Fin 3) := pm (smooth_part hf i) (smooth_part hg j) k
  have df (i j k : Fin 3) := pm hh (smooth_minor hf hg i j) k
  rw [df,df,df]
  simp only [triple,minor]
  rw [dm,dm,dm]
  simp only [dn,Pi.sub_apply,Pi.mul_apply]
  rw [mixed_part hf 2 0,mixed_part hf 1 0,mixed_part hf 2 1,
    mixed_part hg 2 0,mixed_part hg 1 0,mixed_part hg 2 1]
  ring

private abbrev low (a : ℝ) : Cube := Fin.cons 0 (fun _ ↦ a)
private abbrev high (a T : ℝ) : Cube := Fin.cons 1 (fun _ ↦ a+T)
private abbrev face (a T : ℝ) := Icc (fun _ : Fin 2 ↦ a) (fun _ ↦ a+T)

private theorem integral_triple (a T : ℝ) (hT : 0 < T) (f g h : Cube → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (per : ∀ (i : Fin 2) x, (f (x+Pi.single i.succ T),g (x+Pi.single i.succ T),h (x+Pi.single i.succ T)) = (f x,g x,h x)) :
    (∫ x in Icc (low a) (high a T), triple f g h x) =
      (∫ x in face a T, flux f g h 0 (Fin.cons 1 x)) - ∫ x in face a T, flux f g h 0 (Fin.cons 0 x) := by
  have sf (i : Fin 3) : ContDiff ℝ ∞ (flux f g h i) := hh.mul (smooth_minor hf hg _ _)
  have le : low a ≤ high a T := Fin.cons_le_cons.mpr ⟨zero_le_one,fun _ ↦ le_add_of_nonneg_right hT.le⟩
  have res := integral_divergence_of_hasFDerivAt_off_countable' (low a) (high a T) le (flux f g h)
    (fun i ↦ fderiv ℝ (flux f g h i)) ∅ countable_empty (fun i ↦ (sf i).continuous.continuousOn)
    (fun x _ i ↦ ((sf i).differentiable (by simp) x).hasFDerivAt)
    ((continuous_finsetSum _ (fun i _ ↦ (smooth_part (sf i) i).continuous)).continuousOn.integrableOn_compact isCompact_Icc)
  have edge (i : Fin 2) (y : Fin 2 → ℝ) :
      flux f g h i.succ (i.succ.insertNth (a+T) y) = flux f g h i.succ (i.succ.insertNth a y) := by
    let b : Cube := Pi.single i.succ T
    have shift : i.succ.insertNth (a+T) y = (i.succ.insertNth a y + b : Cube) := by
      ext k
      refine i.succ.succAboveCases ?_ (fun j ↦ ?_) k <;> simp [b,Fin.succAbove_ne]
    have pf : ∀ x, f (x+b) = f x := fun x ↦ congrArg Prod.fst (per i x)
    have pg : ∀ x, g (x+b) = g x := fun x ↦ congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (per i x)
    have ph : ∀ x, h (x+b) = h x := fun x ↦ congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (per i x)
    have dp {k : Cube → ℝ} (pk : ∀ x, k (x+b) = k x) (d : Fin 3) (x : Cube) : part k d (x+b) = part k d x := by
      unfold part
      rw [← fderiv_comp_add_right,funext pk]
    simp only [shift,flux,minor,Pi.mul_apply,Pi.sub_apply,dp pf,dp pg,ph]
  change (∫ x in Icc (low a) (high a T), ∑ i, part (flux f g h i) i x) = _ at res
  simp only [flux_div f g h hf hg hh,Fin.sum_univ_succ,Fin.cons_succ,edge,sub_self,Finset.sum_const_zero,add_zero] at res
  simpa only [Fin.zero_succAbove,Fin.insertNth_zero,Fin.cons_zero,comp_def,Fin.cons_succ,cast_eq] using res

private def gate (r y : ℝ) := smoothTransition ((y+r)/(2*r))
private theorem smooth_gate (r : ℝ) : ContDiff ℝ ∞ (gate r) :=
  smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

private theorem support_deriv_gate {r : ℝ} (hr : 0 < r) : support (deriv (gate r)) ⊆ Icc (-r) r := by
  intro x hx
  by_contra out
  rcases not_and_or.mp out with lo | hi
  · have e : gate r =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge lo)] with y hy
      change y < -r at hy
      exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : y+r ≤ 0) (by positivity : 0 ≤ 2*r))
    exact hx (e.deriv_eq.trans (deriv_const ..))
  · have e : gate r =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge hi)] with y hy
      change r < y at hy
      exact smoothTransition.one_of_one_le ((one_le_div (by positivity : 0 < 2*r)).mpr (by linarith : 2*r ≤ y+r))
    exact hx (e.deriv_eq.trans (deriv_const ..))

private theorem integral_deriv_gate {r : ℝ} (hr : 0 < r) : ∫ y, deriv (gate r) y = 1 := by
  have eq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (f := deriv (gate r))
    (fun y (hy : y ∉ Icc (-r) r) ↦ notMem_support.mp (fun nz ↦ hy (support_deriv_gate hr nz)))
  have h₀ : gate r (-r) = 0 := by simp [gate]
  have h₁ : gate r r = 1 := smoothTransition.one_of_one_le ((one_le_div (by positivity : 0 < 2*r)).mpr (by linarith))
  rw [← eq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (smooth_gate r).differentiable (by simp) x)
      (((smooth_gate r).continuous_deriv (by simp)).intervalIntegrable ..),h₀,h₁,sub_zero]

private def spatialWeight (r : ℝ) (x : Cube) := deriv (gate r) (x 0) * density r (Fin.tail x)
private theorem continuous_spatialWeight (r : ℝ) : Continuous (spatialWeight r) :=
  (((smooth_gate r).continuous_deriv (by simp)).comp (continuous_apply _)).mul
    ((continuous_density r).comp (continuous_pi fun j ↦ continuous_apply j.succ))

private theorem integral_spatialWeight {r : ℝ} (hr : 0 < r) :
    (∫ x, spatialWeight r x) = ∫ y, density r y := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let b (z : ℝ × Square) := deriv (gate r) z.1 * density r z.2
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).integral_comp e.measurableEmbedding b
  change (∫ x : Cube, b (e x)) = ∫ z, b z at h
  have eq : ∀ x : Cube, b (e x) = spatialWeight r x := fun x ↦ by rfl
  simp only [eq] at h
  rw [h,show (∫ z, b z) = _ from integral_prod_mul (deriv (gate r)) (density r),integral_deriv_gate hr,one_mul]

private theorem support_spatialWeight {r ε : ℝ} (hr : 0 < r) (he : r < ε) :
    support (spatialWeight r) ⊆ Metric.ball 0 ε := by
  intro x hx
  obtain ⟨hg,hd⟩ := mul_ne_zero_iff.mp (show deriv (gate r) (x 0) * density r (Fin.tail x) ≠ 0 from hx)
  have z := support_deriv_gate hr hg
  have v := density_support hr hd
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff (hr.trans he)]
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr] at v
  intro i
  exact Fin.cases (lt_of_le_of_lt (abs_le.mpr z) he) (fun j ↦ (v j).trans he) i

private def current (r : ℝ) (H : Cube → Cube) (x : Cube) :=
  gate r (H x 0) * density r (Fin.tail (H x)) * minor (fun y ↦ H y 1) (fun y ↦ H y 2) 1 2 x

private theorem integral_det_eq_current (a T r : ℝ) (hT : 0 < T) (H : Cube → Cube) (smooth : ContDiff ℝ ∞ H)
    (per : ∀ (i : Fin 2) x, H (x+Pi.single i.succ T) = H x) :
    (∫ x in Icc (low a) (high a T), (fderiv ℝ H x).det * spatialWeight r (H x)) =
      (∫ x in face a T, current r H (Fin.cons 1 x)) - ∫ x in face a T, current r H (Fin.cons 0 x) := by
  let c (i : Fin 3) (x : Cube) := H x i
  have sc i : ContDiff ℝ ∞ (c i) := (contDiff_apply ℝ _ i).comp smooth
  let f := primitive r ∘ c 1
  let g := primitive r ∘ c 2
  let h := gate r ∘ c 0
  have sp : ContDiff ℝ ∞ (primitive r) := contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (deriv_primitive r x).differentiableAt,(funext fun x ↦ (deriv_primitive r x).deriv) ▸ smooth_bump r⟩
  have e := integral_triple a T hT f g h (sp.comp (sc 1)) (sp.comp (sc 2)) ((smooth_gate r).comp (sc 0)) (by
    intro i x
    simp only [f,g,h,comp_apply,c,per])
  have dp {v : ℝ → ℝ} (i j : Fin 3) (x : Cube) {d : ℝ} (hv : HasDerivAt v d (c i x)) :
      part (v ∘ c i) j x = d * part (c i) j x := by
    have hd := hv.comp_hasFDerivAt x ((sc i).differentiable (by simp) x).hasFDerivAt
    exact DFunLike.congr_fun hd.fderiv (axis3 j)
  have dc (i j : Fin 3) (x : Cube) : part (c i) j x = fderiv ℝ H x (axis3 j) i := by
    have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp x
      (smooth.differentiable (by simp) x).hasFDerivAt)
    exact DFunLike.congr_fun hd.fderiv (axis3 j)
  have df (j x) := dp 1 j x (deriv_primitive r (c 1 x))
  have dg (j x) := dp 2 j x (deriv_primitive r (c 2 x))
  have dh (j x) := dp 0 j x ((smooth_gate r).differentiable (by simp) (c 0 x)).hasDerivAt
  have det (A : Cube →L[ℝ] Cube) : A.det =
      A (axis3 0) 0*(A (axis3 1) 1*A (axis3 2) 2-A (axis3 2) 1*A (axis3 1) 2) +
      A (axis3 1) 0*(A (axis3 2) 1*A (axis3 0) 2-A (axis3 0) 1*A (axis3 2) 2) +
      A (axis3 2) 0*(A (axis3 0) 1*A (axis3 1) 2-A (axis3 1) 1*A (axis3 0) 2) := by
    change A.toLinearMap.det = _
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)),LinearMap.toMatrix_eq_toMatrix',Matrix.det_fin_three]
    simp only [LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,axis3]
    ring
  have body (x) : triple f g h x = (fderiv ℝ H x).det * spatialWeight r (H x) := by
    simp only [triple,minor,f,g,h,Pi.mul_apply,Pi.sub_apply,df,dg,dh,dc,det,spatialWeight,density,c]
    change _ = _ * (deriv (gate r) (H x 0) * (bump r (H x 1)*bump r (H x 2)))
    ring
  have faceEq (x) : flux f g h 0 x = current r H x := by
    change h x * minor f g 1 2 x = _
    simp only [minor,f,g,h,Pi.mul_apply,Pi.sub_apply,df,dg,current,density,c,comp_apply]
    change _ = gate r (H x 0) * (bump r (H x 1)*bump r (H x 2)) * _
    ring
  simpa only [body,faceEq] using e

/-- For a smooth homotopy periodic in its last two coordinates, the change
of depth-weighted planar crossing integrals counts the isolated regular
zeros of its spatial displacement, with their time-dependent signs. -/
private theorem eventually_current_sub_eq_signed_zeros (a T : ℝ) (hT : 0 < T) (H : Cube → Cube)
    (smooth : ContDiff ℝ ∞ H) (per : ∀ (i : Fin 2) x, H (x+Pi.single i.succ T) = H x)
    (S : Finset Cube) (roots : ∀ x, x ∈ S ↔ x ∈ Icc (low a) (high a T) ∧ H x = 0)
    (regular : ∀ x ∈ S, x ∈ interior (Icc (low a) (high a T)) ∧ (fderiv ℝ H x).det ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ x in face a T, current r H (Fin.cons 1 x)) -
      (∫ x in face a T, current r H (Fin.cons 0 x)) =
      (∑ x ∈ S, if 0 < (fderiv ℝ H x).det then (1:ℝ) else -1) * ∫ y, density r y := by
  obtain ⟨V,hV,localize⟩ := exists_nhds_signed_crossing_integral H smooth isCompact_Icc S roots regular
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [self_mem_nhdsWithin,(mem_nhdsWithin_of_mem_nhds ∘ Iio_mem_nhds) hε] with r hr small
  rw [← integral_det_eq_current a T r hT H smooth per,localize _ (continuous_spatialWeight r)
    ((support_spatialWeight hr small).trans ball),integral_spatialWeight hr]

end
end Turaev94.KirbyCalculus.PlanarIntersection
