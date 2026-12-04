/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.LocalShear
public import Turaev94.RibbonGraphs.StandardPosition.CurlProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local writhe and twist exchange on a helicoidal segment

The two shears translate the straight axis radially and then tilt height by
depth. The resulting framed curve has positive picture Jacobian. The motion
works for either sign of the framing integer at all sufficiently small scales
in any prescribed open neighborhood in the slab.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

/-- Straight axial segment carrying the rotating width vector. -/
def helicoidalStrip (k : ℤ) (p : ℝ × ℝ) : Space :=
  ((p.1-1/2)*Real.cos (curlAngle k p.2),(p.1-1/2)*Real.sin (curlAngle k p.2),p.2)

private def curlTranslation (k : ℤ) (R : ℝ) (x : Space) : Space :=
  (R*(Real.cos (curlAngle k x.2.2)-1),R*Real.sin (curlAngle k x.2.2),0)

private def curlTilt (k : ℤ) (x : Space) : Space := (0,0,(k : ℝ)*x.2.1)

private def curledStrip (k : ℤ) (R : ℝ) (p : ℝ × ℝ) : Space :=
  let r := R+(p.1-1/2)
  (r*Real.cos (curlAngle k p.2)-R,r*Real.sin (curlAngle k p.2),
    p.2+(k : ℝ)*(r*Real.sin (curlAngle k p.2)))

private theorem model_shears (k : ℤ) (R : ℝ) (p : ℝ × ℝ) :
    let x := helicoidalStrip k p
    let y := x + curlTranslation k R x
    y + curlTilt k y = curledStrip k R p := by
  ext <;> simp only [helicoidalStrip,curlTranslation,curlTilt,curledStrip,Prod.fst_add,Prod.snd_add] <;> ring

private theorem curled_jacobian (k : ℤ) (R : ℝ) (c : Space) (h u : ℝ) :
    projectedJacobian (fun p ↦ c + h • curledStrip k R p) (1/2,u) =
      h^2 * (Real.cos (curlAngle k u) + R*((k : ℝ)*deriv (curlAngle k) u)) := by
  let p : ℝ × ℝ := (1/2,u)
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dt := ContinuousLinearMap.snd ℝ ℝ ℝ
  have angle := ((contDiff_curlAngle k).differentiable (by decide) u).hasDerivAt
  have c' := angle.cos.comp_hasFDerivAt p dt.hasFDerivAt
  have s' := angle.sin.comp_hasFDerivAt p dt.hasFDerivAt
  have r' := ((dx.hasFDerivAt.sub_const (1/2 : ℝ)).const_add R (x := p))
  have x' := (r'.mul c').sub_const R
  have y' := r'.mul s'
  have z' := dt.hasFDerivAt.add (y'.const_mul (k : ℝ))
  have d := (hasFDerivAt_const h p).smul (x'.prodMk (y'.prodMk z'))
  have df := d.const_add c
  unfold projectedJacobian
  rw [show fderiv ℝ (fun q ↦ c + h • curledStrip k R q) (1/2,u) = _ from df.fderiv]
  simp only [pictureArea,picture,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.prod_apply,
    zero_apply,zero_smul,add_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    show dx p = 1/2 from rfl,show dt p = u from rfl,show dx (1,0) = 1 from rfl,
    show dx (0,1) = 0 from rfl,show dt (1,0) = 0 from rfl,show dt (0,1) = 1 from rfl,sub_self,comp_apply]
  linear_combination (norm := ring_nf) (h^2*R*(k:ℝ)*deriv (curlAngle k) u) * Real.sin_sq_add_cos_sq (curlAngle k u)

/-- Insert a blackboard curl model of any signed framing in an arbitrarily
small neighborhood. The actual moved chart has strictly positive central
picture Jacobian along the entire axis, including both straight extensions. -/
theorem exists_helicoidal_curl_exchange (k : ℤ) {c : Space} {U : Set Space} (op : IsOpen U)
    (inside : ∀ x ∈ U, x.2.2 ∈ Ioo (0 : ℝ) 1) (mem : c ∈ U) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ (I : AmbientIsotopy) (K : Set Space), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, I.endpoint x = x) ∧ ∀ u : ℝ,
        0 < projectedJacobian (fun p ↦ I.endpoint (c + h • helicoidalStrip k p)) (1/2,u) := by
  obtain ⟨R,_,pos⟩ := exists_positive_curl_radius k
  let v := curlTranslation k R
  let w := curlTilt k
  have θ : ContDiff ℝ ∞ (fun x : Space ↦ curlAngle k x.2.2) := (contDiff_curlAngle k).comp contDiff_snd.snd
  have sv : ContDiff ℝ ∞ v := (contDiff_const.mul (θ.cos.sub contDiff_const)).prodMk
    ((contDiff_const.mul θ.sin).prodMk contDiff_const)
  have sw : ContDiff ℝ ∞ w := contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.mul contDiff_snd.fst))
  have cv : Continuous (helicoidalStrip k) := by
    have ht := (contDiff_curlAngle k).continuous.comp (continuous_snd (X := ℝ))
    exact ((continuous_fst.sub continuous_const).mul (Real.continuous_cos.comp ht)).prodMk
      (((continuous_fst.sub continuous_const).mul (Real.continuous_sin.comp ht)).prodMk continuous_snd)
  let S := helicoidalStrip k '' unitSquare
  have hc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image cv
  have shear := AmbientIsotopy.exists_scaled_shears v w sv sw
    (fun a x ↦ by simp [v,curlTranslation]) (fun a x ↦ by simp [w,curlTilt]) hc op inside mem
  filter_upwards [shear,self_mem_nhdsWithin] with h ⟨I,K,cp,sub,fix,zero,agree⟩ hh
  refine ⟨I,K,cp,sub,fix,fun u ↦ ?_⟩
  have germ : (fun p ↦ I.endpoint (c+h • helicoidalStrip k p)) =ᶠ[𝓝 (1/2,u)]
      (fun p ↦ c+h • curledStrip k R p) := by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · have hp : (1/2,u) ∈ unitSquare := ⟨by norm_num,hu⟩
      filter_upwards [cv.continuousAt (x := (1/2,u)) |>.eventually (agree _ ⟨_,hp,rfl⟩)] with p he
      exact he.trans (congrArg (fun x : Space ↦ c+h • x) (model_shears k R p))
    · filter_upwards [continuous_snd.continuousAt (x := ((1/2 : ℝ),u)) |>.preimage_mem_nhds
          (isClosed_Icc.isOpen_compl.mem_nhds hu)] with p hp
      have outside : p.2 ≤ 0 ∨ 1 ≤ p.2 := (not_and_or.mp (show ¬(0 ≤ p.2 ∧ p.2 ≤ 1) from hp)).imp
        (fun h ↦ (lt_of_not_ge h).le) (fun h ↦ (lt_of_not_ge h).le)
      obtain ⟨cs,sn⟩ := curlAngle_end_values k outside
      have zv : v (helicoidalStrip k p) = 0 := by simp [v,helicoidalStrip,curlTranslation,cs,sn]
      have zw : w (helicoidalStrip k p) = 0 := by simp [w,helicoidalStrip,curlTilt,sn]
      rw [zero _ zv zw]
      apply congrArg (fun x : Space ↦ c+h • x)
      simp only [← model_shears k R p,show curlTranslation k R (helicoidalStrip k p) = 0 from zv,
        add_zero,show curlTilt k (helicoidalStrip k p) = 0 from zw]
  have eq : projectedJacobian (fun p ↦ I.endpoint (c+h • helicoidalStrip k p)) (1/2,u) =
      projectedJacobian (fun p ↦ c+h • curledStrip k R p) (1/2,u) := by simp only [projectedJacobian,germ.fderiv_eq]
  exact eq ▸ curled_jacobian k R c h u ▸ mul_pos (sq_pos_of_pos hh) (pos u)

end

end Turaev94.RibbonGraphs.StandardPosition
