/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# An embedded attaching band for a geometric handle slide

Join the two inward-facing arcs on the holes in the model pair of pants.
At a fixed transverse parameter the band follows the horizontal segment
between the arcs. Its interior misses both boundary circles. Mapping the
rectangle into space gives the band between the moving core and the framed
parallel with exactly the base intersections prescribed by the slide.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real Function
open scoped ContDiff

namespace EmbeddedPants

noncomputable section

private def width (s : ℝ) := 1 - cos (s-1/2)/4
private def bandCoord (p : ℝ × ℝ) : ℂ := ⟨(2*p.2-1)*width p.1,sin (p.1-1/2)/4⟩

private theorem smooth_width : ContDiff ℝ ∞ width :=
  contDiff_const.sub ((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).div_const _)

private theorem smooth_bandCoord : ContDiff ℝ ∞ bandCoord := by
  unfold bandCoord
  rw [show (fun p : ℝ × ℝ ↦ (⟨(2*p.2-1)*width p.1,sin (p.1-1/2)/4⟩ : ℂ)) =
    fun p ↦ Complex.ofRealCLM ((2*p.2-1)*width p.1) + Complex.ofRealCLM (sin (p.1-1/2)/4) * Complex.I by
      funext p; exact Complex.mk_eq_add_mul_I ..]
  exact (Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul contDiff_snd).sub contDiff_const).mul
    (smooth_width.comp contDiff_fst))).add ((Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_sin.comp (contDiff_fst.sub contDiff_const)).div_const _)).mul contDiff_const)

private theorem width_pos (s : ℝ) : 0 < width s := by unfold width; linarith [cos_le_one (s-1/2)]
private theorem angle_mem {s : ℝ} (h : s ∈ Icc 0 1) : s-1/2 ∈ Ioo (-(π/2)) (π/2) := by
  constructor <;> linarith [pi_gt_three,h.1,h.2]

private theorem bandCoord_inj : InjOn bandCoord unitSquare := by
  intro p hp q hq eq
  have im := congrArg Complex.im eq
  change sin (p.1-1/2)/4 = sin (q.1-1/2)/4 at im
  have he := Real.injOn_sin (Ioo_subset_Icc_self (angle_mem hp.1)) (Ioo_subset_Icc_self (angle_mem hq.1))
    (by linarith : sin (p.1-1/2) = sin (q.1-1/2))
  have hs : p.1 = q.1 := by linarith
  have re := congrArg Complex.re eq
  change (2*p.2-1)*width p.1 = (2*q.2-1)*width q.1 at re
  rw [hs] at re
  have := mul_right_cancel₀ (width_pos _).ne' re
  exact Prod.ext hs (by linarith)

private theorem bandCoord_regular (p : ℝ × ℝ) (hp : p ∈ unitSquare) : Injective (fderiv ℝ bandCoord p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have projZero (A : ℂ →L[ℝ] ℝ) : fderiv ℝ (A ∘ bandCoord) p v = 0 := by
    rw [fderiv_comp p A.differentiableAt (smooth_bandCoord.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,hv,map_zero]
  have im := projZero Complex.imCLM
  let g (s : ℝ) := sin (s-1/2)/4
  have dg : HasDerivAt g (cos (p.1-1/2)/4) p.1 := by
    exact ((Real.hasDerivAt_sin _).comp_sub_const p.1 (1/2)).div_const 4
  have di := dg.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  change fderiv ℝ (g ∘ Prod.fst) p v = 0 at im
  rw [di.fderiv] at im
  change (cos (p.1-1/2)/4)*v.1 = 0 at im
  have pos := cos_pos_of_mem_Ioo (angle_mem hp.1)
  have h₁ : v.1 = 0 := (mul_eq_zero.mp im).resolve_left (by positivity)
  have re := projZero Complex.reCLM
  change fderiv ℝ ((fun x : ℝ × ℝ ↦ 2*x.2-1) * (width ∘ Prod.fst)) p v = 0 at re
  have dr := (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul 2).sub_const 1).mul
    ((smooth_width.differentiable (by simp) p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))
  rw [dr.fderiv] at re
  change (2*p.2-1) * (fderiv ℝ width p.1 v.1) + width p.1 * (2*v.2) = 0 at re
  simp only [h₁,map_zero,mul_zero,zero_add] at re
  have := (mul_eq_zero.mp re).resolve_left (width_pos _).ne'
  exact Prod.ext h₁ (by change v.2 = 0; linarith)

private theorem band_bounds {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    1/4 ≤ ‖bandCoord p + 1‖ ∧ 1/4 ≤ ‖bandCoord p - 1‖ ∧
    (‖bandCoord p + 1‖ = 1/4 → p.2 = 0) ∧ (‖bandCoord p - 1‖ = 1/4 → p.2 = 1) := by
  let c := cos (p.1-1/2)
  let s := sin (p.1-1/2)
  let w := width p.1
  have cw : w = 1-c/4 := rfl
  have cpos : 0 < c := cos_pos_of_mem_Ioo (angle_mem hp.1)
  have wp : 0 < w := width_pos _
  have trig : s^2+c^2 = 1 := sin_sq_add_cos_sq _
  have sq (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by simpa [Complex.normSq_apply,pow_two] using Complex.sq_norm z
  have plus : ‖bandCoord p+1‖^2 - (1/4:ℝ)^2 = (2*p.2*w)*(c/2+2*p.2*w) := by
    rw [sq]; simp only [bandCoord,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,add_zero]
    change ((2*p.2-1)*w+1)^2+(s/4)^2-_ = _
    rw [cw]; linear_combination trig/16
  have minus : ‖bandCoord p-1‖^2 - (1/4:ℝ)^2 = (2*(1-p.2)*w)*(c/2+2*(1-p.2)*w) := by
    rw [sq]; simp only [bandCoord,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
    change ((2*p.2-1)*w-1)^2+(s/4)^2-_ = _
    rw [cw]; linear_combination trig/16
  have h₀ := hp.2.1
  have h₁ := sub_nonneg.mpr hp.2.2
  have A : 0 ≤ 2*p.2*w := by positivity
  have B : 0 ≤ 2*(1-p.2)*w := by positivity
  refine ⟨by nlinarith [norm_nonneg (bandCoord p+1),mul_nonneg A (show 0 ≤ c/2+2*p.2*w by linarith)],
    by nlinarith [norm_nonneg (bandCoord p-1),mul_nonneg B (show 0 ≤ c/2+2*(1-p.2)*w by linarith)],?_,?_⟩
  · intro e
    rw [e,sub_self] at plus
    rcases mul_eq_zero.mp plus.symm with zero | zero
    · rcases mul_eq_zero.mp zero with zero | zero <;> linarith
    · linarith
  · intro e
    rw [e,sub_self] at minus
    rcases mul_eq_zero.mp minus.symm with zero | zero
    · rcases mul_eq_zero.mp zero with zero | zero <;> linarith
    · linarith

private theorem coord_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) : bandCoord p ∈ pantsDomain := by
  have A : |(bandCoord p).re| ≤ 1 := by
    change |(2*p.2-1)*width p.1| ≤ 1
    rw [abs_mul,abs_of_pos (width_pos _)]
    have bound : |2*p.2-1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    have w : width p.1 ≤ 1 := by unfold width; linarith [cos_pos_of_mem_Ioo (angle_mem hp.1)]
    exact (mul_le_mul_of_nonneg_right bound (width_pos _).le).trans (by rwa [one_mul])
  have B : |(bandCoord p).im| ≤ 1 := by
    change |sin (p.1-1/2)/4| ≤ 1
    rw [abs_div]; linarith [abs_sin_le_one (p.1-1/2),abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans (by linarith), (band_bounds hp).1,(band_bounds hp).2.1⟩

/-- A smooth rectangle in the pants whose opposite bases are arcs of the
two inner boundary components. -/
private def attachingBand (P : EmbeddedPants) : Rectangle where
  param := P.chart ∘ bandCoord
  smooth := P.smooth.comp smooth_bandCoord
  immersion p hp := by
    rw [fderiv_comp p (P.smooth.differentiable (by simp) _) (smooth_bandCoord.differentiable (by simp) _)]
    exact (P.regular _ (coord_mem hp)).comp (bandCoord_regular p hp)
  embedding := fun _ hu _ hv he ↦ bandCoord_inj hu hv (P.embedded (coord_mem hu) (coord_mem hv) he)

private theorem band_bottom (s : ℝ) : bandCoord (s,0) = circleMap (-1) (1/4) (s-1/2) := by
  rw [show circleMap (-1) (1/4) (s-1/2) = -1 + circleMap 0 (1/4) (s-1/2) by simp [circleMap]]
  apply Complex.ext <;> simp [bandCoord,width,circleMap_zero_re,circleMap_zero_im] <;> ring

private theorem band_top (s : ℝ) : bandCoord (s,1) = circleMap 1 (1/4) (π-(s-1/2)) := by
  rw [show circleMap 1 (1/4) (π-(s-1/2)) = 1 + circleMap 0 (1/4) (π-(s-1/2)) by simp [circleMap]]
  apply Complex.ext <;> simp [bandCoord,width,circleMap_zero_re,circleMap_zero_im,Real.cos_pi_sub,Real.sin_pi_sub] <;> ring

end
end EmbeddedPants

namespace HandleSlide

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m}

/-- The embedded pants supply an actual attaching rectangle. Its bottom
and top bases lie along specified arcs of the moving and parallel cores.
Only those bases meet their respective cores, and the framed parallel's
annulus meets the rectangle precisely along its top base. -/
theorem exists_attachingBand (h : HandleSlide P Q) : ∃ B : Rectangle,
    B.support ⊆ h.pants.chart '' pantsDomain ∧
    (∀ u, B.param (u,0) = P.link.curve h.moving (u-1/2)) ∧
    (∀ u, B.param (u,1) = h.parallel.curve 1 (if h.sameDirection then π-(u-1/2) else -(π-(u-1/2)))) ∧
    B.support ∩ range (P.link.curve h.moving) = B.base .bottom ∧
    B.support ∩ h.annulus.support = B.base .top ∧
    (∀ k, k ≠ h.moving → Disjoint B.support (range (P.link.curve k))) ∧
    Disjoint B.support P.graph.surface.support := by
  let B := h.pants.attachingBand
  have inside : B.support ⊆ h.pants.chart '' pantsDomain := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,EmbeddedPants.coord_mem hp,rfl⟩
  have bot u : B.param (u,0) = _ :=
    (congrArg h.pants.chart (EmbeddedPants.band_bottom u)).trans (h.bottom_moving _)
  have top u : B.param (u,1) = _ :=
    (congrArg h.pants.chart (EmbeddedPants.band_top u)).trans (h.bottom_parallel _)
  have inner (c : ℂ) (hc : c = -1 ∨ c = 1) (u : ℝ) : circleMap c (1/4) u ∈ pantsDomain := by
    let x := circleMap c (1/4) u
    have d : dist x c = 1/4 := Metric.mem_sphere.mp (circleMap_mem_sphere _ (by norm_num) _)
    have a := dist_triangle x c 0
    rcases hc with rfl | rfl
    · have b := dist_triangle (-1:ℂ) x 1
      rw [dist_comm (-1:ℂ) x] at b
      change ‖x‖ ≤ 3 ∧ 1/4 ≤ ‖x+1‖ ∧ 1/4 ≤ ‖x-1‖
      norm_num [dist_eq_norm] at a b d
      exact ⟨by linarith,by linarith,by linarith⟩
    · have b := dist_triangle (1:ℂ) x (-1)
      rw [dist_comm (1:ℂ) x] at b
      change ‖x‖ ≤ 3 ∧ 1/4 ≤ ‖x+1‖ ∧ 1/4 ≤ ‖x-1‖
      norm_num [dist_eq_norm] at a b d
      exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨B,inside,bot,top,?_,?_,fun k hk ↦ (h.pants_disjoint k hk).mono_left inside,h.pants_graph.mono_left inside⟩
  · ext x
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,t,ht⟩
      have eq := h.pants.embedded (EmbeddedPants.coord_mem hp) (inner (-1) (.inl rfl) t)
        (ht.symm.trans (h.bottom_moving t).symm)
      have rad := Metric.mem_sphere.mp (circleMap_mem_sphere (-1:ℂ) (by norm_num : (0:ℝ) ≤ 1/4) t)
      rw [dist_eq_norm,sub_neg_eq_add,← eq] at rad
      have e := (EmbeddedPants.band_bounds hp).2.2.1 rad
      exact ⟨p.1,hp.1,congrArg B.param (Prod.ext rfl e.symm)⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨B.base_subset_support _ ⟨t,ht,rfl⟩,_,(bot t).symm⟩
  · ext x
    constructor
    · rintro ⟨hb,ha⟩
      have hpar : x ∈ range (h.parallel.curve 1) := by rw [← h.pants_annulus]; exact ⟨inside hb,ha⟩
      obtain ⟨p,hp,rfl⟩ := hb
      obtain ⟨t,ht⟩ := hpar
      let v := if h.sameDirection then t else -t
      have et : (if h.sameDirection then v else -v) = t := by cases e : h.sameDirection <;> simp [v,e]
      have bound := h.bottom_parallel v
      rw [et] at bound
      have eq := h.pants.embedded (EmbeddedPants.coord_mem hp) (inner 1 (.inr rfl) v) (ht.symm.trans bound.symm)
      have rad := Metric.mem_sphere.mp (circleMap_mem_sphere (1:ℂ) (by norm_num : (0:ℝ) ≤ 1/4) v)
      rw [dist_eq_norm,← eq] at rad
      have e := (EmbeddedPants.band_bounds hp).2.2.2 rad
      exact ⟨p.1,hp.1,congrArg B.param (Prod.ext rfl e.symm)⟩
    · rintro ⟨u,hu,rfl⟩
      have mem : B.param (u,1) ∈ range (h.parallel.curve 1) := ⟨_,(top u).symm⟩
      rw [← h.pants_annulus] at mem
      exact ⟨B.base_subset_support _ ⟨u,hu,rfl⟩,mem.2⟩

end HandleSlide
end Turaev94.KirbyCalculus
