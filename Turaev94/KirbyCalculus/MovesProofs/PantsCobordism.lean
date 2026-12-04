/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth pieces of the band-sum cobordism

Split the outer circle of the pair of pants into two semicircles. They
deform to two tangent circles about the holes, with matching end paths on the
two halves. Each tangent circle then contracts to the corresponding incoming
boundary. Every point of both homotopies stays on the embedded pants.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.EmbeddedPants

open Set Real RibbonGraphs
open scoped ContDiff

noncomputable section

private def angle (u : ℝ) := π*u-π/2

private def halfCircle (u : ℝ) : ℂ := circleMap 0 1 (angle u)

private def outer (t u : ℝ) : ℂ :=
  let z := halfCircle u
  (((1-t)*3+t*(2*z.re) : ℝ) : ℂ)*z

private def inner (t u : ℝ) : ℂ := circleMap 1 (1-t*(3/4)) (2*angle u)

private theorem half_norm (u : ℝ) : ‖halfCircle u‖ = 1 := by simp [halfCircle]

private theorem outer_mem {t u : ℝ} (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    outer t u ∈ pantsDomain := by
  let z := halfCircle u
  let a := (1-t)*3+t*(2*z.re)
  have xpos : 0 ≤ z.re := by
    simp only [z,halfCircle,circleMap_zero_re,one_mul,angle,cos_sub_pi_div_two]
    exact sin_nonneg_of_mem_Icc ⟨mul_nonneg pi_pos.le hu.1,by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hu.2)]⟩
  have xu : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq (half_norm u)
  have low : 2*z.re ≤ a := by dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 3-2*z.re by linarith)]
  have high : a ≤ 3 := by dsimp [a]; nlinarith [mul_nonneg ht.1 (show 0 ≤ 3-2*z.re by linarith)]
  have ha : 0 ≤ a := by linarith
  have unit : z.re*z.re+z.im*z.im = 1 := by
    have e := Complex.sq_norm z
    rw [half_norm u] at e
    simpa only [one_pow,Complex.normSq_apply] using e.symm
  change ‖(a:ℂ)*z‖ ≤ 3 ∧ 1/4 ≤ ‖(a:ℂ)*z+1‖ ∧ 1/4 ≤ ‖(a:ℂ)*z-1‖
  have zn : ‖z‖ = 1 := half_norm u
  refine ⟨by simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,zn,mul_one] using high,?_,?_⟩
  · have e := Complex.re_le_norm ((a:ℂ)*z+1)
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.one_re] at e
    linarith [mul_nonneg ha xpos]
  · have e := Complex.sq_norm ((a:ℂ)*z-1)
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,zero_mul,sub_zero,add_zero] at e
    have sq : 1 ≤ ‖(a:ℂ)*z-1‖^2 := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr low),congrArg (fun b : ℝ ↦ a^2*b) unit]
    nlinarith [norm_nonneg ((a:ℂ)*z-1)]

private theorem neg_mem {z : ℂ} (h : z ∈ pantsDomain) : -z ∈ pantsDomain := by
  obtain ⟨hn,hp,hm⟩ := h
  change ‖-z‖ ≤ 3 ∧ 1/4 ≤ ‖-z+1‖ ∧ 1/4 ≤ ‖-z-1‖
  simpa only [norm_neg,show -z+1 = -(z-1) by ring,show -z-1 = -(z+1) by ring] using And.intro hn ⟨hm,hp⟩

private theorem inner_mem {t u : ℝ} (ht : t ∈ Icc 0 1) : inner t u ∈ pantsDomain := by
  let z := inner t u
  have lo : 1/4 ≤ 1-t*(3/4) := by linarith [ht.2]
  have hi : 1-t*(3/4) ≤ 1 := by linarith [ht.1]
  have d : dist z 1 = 1-t*(3/4) := Metric.mem_sphere.mp (circleMap_mem_sphere _ (by linarith) _)
  have e := dist_triangle z 1 0
  have e' := dist_triangle (-1:ℂ) z 1
  rw [dist_comm (-1:ℂ) z,d] at e'
  rw [d] at e
  norm_num [dist_eq_norm] at e e' d
  change ‖z‖ ≤ 3 ∧ 1/4 ≤ ‖z+1‖ ∧ 1/4 ≤ ‖z-1‖
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem join (u : ℝ) : outer 1 u = inner 0 u := by
  let z := halfCircle u
  have e : (2*z.re : ℂ)*z = 1+z*z := by
    have hz := Complex.sq_norm z
    rw [half_norm u] at hz
    simp only [one_pow,Complex.normSq_apply] at hz
    apply Complex.ext <;> simp <;> nlinarith
  have circle := circleMap_zero_mul 1 1 (angle u) (angle u)
  simp only [one_mul,← two_mul] at circle
  change ((↑((1-1)*3+1*(2*z.re)) : ℂ)*z) = _
  rw [sub_self,zero_mul,zero_add,one_mul,Complex.ofReal_mul]
  change (2*z.re : ℂ)*z = _
  rw [e,show z*z = circleMap 0 1 (2*angle u) from circle]
  simp [inner,circleMap]

/-- A smooth two-stage sweep of each half of the pants. The outer trajectories
share their side edges in opposite order. The inner trajectories are closed
circles and end at radius one quarter with their increasing angular parameters. -/
theorem exists_boundary_homotopies (P : EmbeddedPants) :
    ∃ (H J : Bool → ℝ × ℝ → Space), (∀ b, ContDiff ℝ ∞ (H b) ∧ ContDiff ℝ ∞ (J b)) ∧
      (∀ b, ∀ t ∈ Icc 0 1, ∀ u ∈ Icc 0 1,
        H b (t,u) ∈ P.chart '' pantsDomain ∧ J b (t,u) ∈ P.chart '' pantsDomain) ∧
      (∀ t, H true (t,0) = H false (t,1) ∧ H true (t,1) = H false (t,0)) ∧
      (∀ b u, H b (1,u) = J b (0,u)) ∧ (∀ b t, J b (t,0) = J b (t,1)) ∧
      (∀ u, H true (0,u) = P.chart (circleMap 0 3 (π*u-π/2)) ∧
        H false (0,u) = P.chart (-circleMap 0 3 (π*u-π/2))) ∧
      ∀ u, J true (1,u) = P.chart (circleMap 1 (1/4) (2*(π*u-π/2))) ∧
        J false (1,u) = P.chart (-circleMap 1 (1/4) (2*(π*u-π/2))) := by
  let side (b : Bool) (z : ℂ) := if b then z else -z
  refine ⟨fun b p ↦ P.chart (side b (outer p.1 p.2)),fun b p ↦ P.chart (side b (inner p.1 p.2)),?_,?_,?_,?_,?_,?_,?_⟩
  · have half : ContDiff ℝ ∞ halfCircle := (contDiff_circleMap (0:ℂ) 1).comp (by unfold angle; fun_prop)
    have re : ContDiff ℝ ∞ (fun u ↦ (halfCircle u).re) := Complex.reCLM.contDiff.comp half
    have o : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ outer p.1 p.2) := by
      apply (Complex.ofRealCLM.contDiff.comp _).mul (half.comp contDiff_snd)
      change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (1-p.1)*3+p.1*(2*(halfCircle p.2).re))
      exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul (contDiff_const.mul (re.comp contDiff_snd)))
    have j : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ inner p.1 p.2) := by
      have rot := (contDiff_circleMap (0:ℂ) 1).comp (show ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 2*angle p.2) by unfold angle; fun_prop)
      have rr : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ((1-p.1*(3/4) : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub (contDiff_fst.mul contDiff_const)))
      simpa [inner,circleMap] using contDiff_const.add (rr.mul rot)
    intro b
    cases b
    · exact ⟨P.smooth.comp o.neg,P.smooth.comp j.neg⟩
    · exact ⟨P.smooth.comp o,P.smooth.comp j⟩
  · intro b t ht u hu
    cases b
    · exact ⟨mem_image_of_mem _ (neg_mem (outer_mem ht hu)),mem_image_of_mem _ (neg_mem (inner_mem ht))⟩
    · exact ⟨mem_image_of_mem _ (outer_mem ht hu),mem_image_of_mem _ (inner_mem ht)⟩
  · intro t
    have a : halfCircle 0 = -Complex.I := by
      apply Complex.ext <;> simp [halfCircle,angle,circleMap_zero_re,circleMap_zero_im]
    have b : halfCircle 1 = Complex.I := by simp [halfCircle,angle,show π-π/2 = π/2 by ring,circleMap]
    simp [side,outer,a,b]
  · intro b u
    exact congrArg (fun z ↦ P.chart (side b z)) (join u)
  · intro b t
    have e : 2*angle 0 + 2*π = 2*angle 1 := by unfold angle; ring
    change P.chart (side b (inner t 0)) = P.chart (side b (inner t 1))
    rw [inner,inner,← e,periodic_circleMap 1 (1-t*(3/4)) (2*angle 0)]
  · intro u
    have val : outer 0 u = circleMap 0 3 (angle u) := by simp [outer,halfCircle,circleMap]
    simp [side,val,angle]
  · intro u
    norm_num [inner,side,angle]

end
end Turaev94.KirbyCalculus.EmbeddedPants
