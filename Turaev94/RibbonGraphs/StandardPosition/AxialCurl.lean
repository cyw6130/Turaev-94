/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CurlExchange
public import Turaev94.RibbonGraphs.StandardPosition.FrameCoefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The curl exchange on oriented vertical tangent planes

The first derivative of the model strip on its axis consists of the rotating
horizontal width vector and the upward unit vector. Thus the curl moves any
positively oriented pair spanning the same plane to positive blackboard
Jacobian, including a material width with an arbitrary axial component.

Reversing the velocity reverses the normalized picture normal. The reversed
height profile reverses the sine of the winding angle as well, so both
material tangents change sign and the projected orientation stays positive.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Function Filter
open scoped ContDiff Topology

private theorem model_axis_jacobian (I : AmbientIsotopy) (c : Space) (h s : ℝ) (k : ℤ) :
    let L := fderiv ℝ I.endpoint (c + h • (0,0,s))
    projectedJacobian (fun p ↦ I.endpoint (c + h • helicoidalStrip k p)) (1/2,s) =
      h^2 * pictureArea (picture (L (Real.cos (curlAngle k s),Real.sin (curlAngle k s),0)))
        (picture (L (0,0,1))) := by
  intro L
  let p : ℝ × ℝ := (1/2,s)
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dt := ContinuousLinearMap.snd ℝ ℝ ℝ
  have angle := ((contDiff_curlAngle k).differentiable (by decide) s).hasDerivAt
  have c' := angle.cos.comp_hasFDerivAt p dt.hasFDerivAt
  have s' := angle.sin.comp_hasFDerivAt p dt.hasFDerivAt
  have r' := dx.hasFDerivAt.sub_const (1/2 : ℝ) (x := p)
  have d := ((hasFDerivAt_const h p).smul ((r'.mul c').prodMk ((r'.mul s').prodMk dt.hasFDerivAt))).const_add c
  let F (u : ℝ × ℝ) := c + h • helicoidalStrip k u
  have val : F p = c+h • (0,0,s) := by simp [F,helicoidalStrip,p]
  have df : HasFDerivAt F _ p := d
  have deriv := (I.differentiable_endpoint (F p)).hasFDerivAt.comp p df
  have w : fderiv ℝ F p (1,0) = h • (Real.cos (curlAngle k s),Real.sin (curlAngle k s),0) := by
    rw [df.fderiv]
    simp [p,dx,dt]
  have z : fderiv ℝ F p (0,1) = h • (0,0,1) := by
    rw [df.fderiv]
    simp [p,dx,dt]
  have comp (v : ℝ × ℝ) : fderiv ℝ (I.endpoint ∘ F) p v = L (fderiv ℝ F p v) := by
    rw [fderiv_comp p (I.differentiable_endpoint _) df.differentiableAt,ContinuousLinearMap.comp_apply,val]
  change pictureArea (picture (fderiv ℝ (I.endpoint ∘ F) p (1,0))) (picture (fderiv ℝ (I.endpoint ∘ F) p (0,1))) = _
  rw [comp,comp,w,z,map_smul,map_smul]
  simp only [pictureArea,picture,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- The compactly supported curl exchange makes the oriented rotating planes
positive at every real height on a fixed vertical axis. -/
theorem exists_positive_axial_curl (k : ℤ) {c : Space} {U : Set Space} (op : IsOpen U)
    (inside : ∀ x ∈ U, x.2.2 ∈ Ioo (0 : ℝ) 1) (mem : c ∈ U) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ (I : AmbientIsotopy) (K : Set Space), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, I.endpoint x = x) ∧ ∀ z : ℝ,
        let L := fderiv ℝ I.endpoint (c.1,c.2.1,z)
        let θ := curlAngle k ((z-c.2.2)/h)
        0 < pictureArea (picture (L (Real.cos θ,Real.sin θ,0))) (picture (L (0,0,1))) := by
  filter_upwards [exists_helicoidal_curl_exchange k op inside mem,self_mem_nhdsWithin] with h ⟨I,K,cp,sub,fix,axis⟩ hp
  refine ⟨I,K,cp,sub,fix,fun z ↦ ?_⟩
  let s := (z-c.2.2)/h
  have he : c + h • (0,0,s) = (c.1,c.2.1,z) := by
    ext <;> simp [s]
    field_simp [ne_of_gt hp]
    ring
  have pos := axis s
  rw [model_axis_jacobian,he] at pos
  exact pos_of_mul_pos_right pos (sq_nonneg _)

/-- The orientation test is invariant under longitudinal drift and uses the
product of the material width and height velocity. -/
theorem axial_pictureArea (L : Space →L[ℝ] Space) (b : Space) (a r d : ℝ) :
    pictureArea (picture (L (a • (d • (0,0,1)) + r • b))) (picture (L (d • (0,0,1)))) =
      (r*d) * pictureArea (picture (L b)) (picture (L (0,0,1))) := by
  simp only [map_smul,map_add,pictureArea,picture,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Turaev94.RibbonGraphs.StandardPosition

namespace Turaev94.RibbonGraphs.StandardPosition

open Set

/-- Either orientation of a vertical arc has positive material Jacobian after
the axial curl, with the corresponding increasing or decreasing profile. -/
theorem oriented_axial_curl_pos (L : Space →L[ℝ] Space) (n : ℤ) (s v d : ℝ)
    (dir : (0 < d ∧ v = Real.smoothTransition s) ∨ (d < 0 ∧ v = 1-Real.smoothTransition s))
    (axis : 0 < pictureArea (picture (L (Real.cos (curlAngle n s),Real.sin (curlAngle n s),0)))
      (picture (L (0,0,1)))) {T W : Space} (vel : T = (0,0,d)) (a r : ℝ) (pos : 0 < r)
    (width : let h := (Real.sqrt (pictureSpeedSq T))⁻¹
             let θ := (n : ℝ)*(2*Real.pi)*v
             W = a • T + r • ((Real.cos θ) • (h*T.2.2,0,-(h*T.1)) + (Real.sin θ) • (0,1,0))) :
    0 < pictureArea (picture (L W)) (picture (L T)) := by
  let θ := curlAngle n s
  let b : Space := (Real.cos θ,Real.sin θ,0)
  subst T
  have norm : Real.sqrt (pictureSpeedSq ((0,0,d) : Space)) = |d| := by simp [pictureSpeedSq,Real.sqrt_sq_eq_abs]
  have axial : ((0,0,d) : Space) = d • (0,0,1) := by ext <;> simp
  dsimp only at width
  rw [norm] at width
  rcases dir with ⟨hd,rfl⟩|⟨hd,rfl⟩
  · have form : W = a • (d • (0,0,1)) + r • b := by
      rw [← axial,width,abs_of_pos hd]
      congr 2
      ext <;> simp [b,θ,curlAngle,hd.ne']
    rw [form,axial,axial_pictureArea]
    exact mul_pos (mul_pos pos hd) axis
  · have ang : (n : ℝ)*(2*Real.pi)*(1-Real.smoothTransition s) = (n : ℝ)*(2*Real.pi)-θ := by
      dsimp [θ,curlAngle]; ring
    have form : W = a • (d • (0,0,1)) + (-r) • b := by
      rw [← axial,width,abs_of_neg hd,ang,Real.cos_int_mul_two_pi_sub,Real.sin_int_mul_two_pi_sub]
      ext <;> simp [b,hd.ne]
    rw [form,axial,axial_pictureArea]
    exact mul_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr pos) hd) axis

end Turaev94.RibbonGraphs.StandardPosition
