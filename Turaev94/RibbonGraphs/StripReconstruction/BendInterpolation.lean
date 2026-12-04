/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.BendCollar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A path of embedded rectangles between the two cup charts

Interpolate the horizontal ray direction and the positive radial scale
separately. The ray slope stays strictly increasing at every time.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.QuadraticBend

open Set
open scoped ContDiff

noncomputable section

/-- Horizontal ray direction during the deformation to the literal bend. -/
def rayX (a t : ℝ) := (1-a)*horizontal t + a*Bend.dirX t

/-- Relative radius during the deformation to the literal bend. -/
def rayScale (a t : ℝ) := (1-a) + a*Bend.inverseWidth t

theorem smooth_rayX (a : ℝ) : ContDiff ℝ ∞ (rayX a) := by
  unfold rayX Bend.dirX
  have hh := smooth_horizontal
  fun_prop

theorem smooth_rayScale (a : ℝ) : ContDiff ℝ ∞ (rayScale a) :=
  contDiff_const.add (contDiff_const.mul Bend.smooth_inverseWidth)

theorem rayScale_pos {a : ℝ} (ha : a ∈ Icc 0 1) (t : ℝ) : 0 < rayScale a t := by
  have inv : 0 < Bend.inverseWidth t := inv_pos.mpr (Bend.normalizer_pos _)
  rcases ha.1.eq_or_lt with h | h
  · rw [← h]; simp [rayScale]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ha.2) (mul_pos h inv)

private theorem rayX_deriv (a t : ℝ) :
    deriv (rayX a) t = (1-a)*deriv horizontal t + a*2 := by
  have h := (((smooth_horizontal.differentiable (by decide) t).hasDerivAt).const_mul (1-a)).add
    ((((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul a)
  change deriv ((fun y ↦ (1-a)*horizontal y) + (fun y ↦ a*(2*id y-1))) t = _
  simpa only [mul_one] using h.deriv

private theorem ray_det_pos {a t : ℝ} (ha : a ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    0 < rayX a t*(2*t-1) + deriv (rayX a) t*depth t := by
  have old := determinant_pos ht
  have new : 0 < (2*t-1)^2 + 2*depth t := by
    unfold depth
    nlinarith only [sq_nonneg (2*t-1)]
  rw [rayX_deriv]
  calc
    0 < (1-a)*(horizontal t*(2*t-1)+deriv horizontal t*depth t) +
        a*((2*t-1)^2+2*depth t) := by
      rcases ha.1.eq_or_lt with eq | pos
      · simpa [← eq] using old
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) old.le) (mul_pos pos new)
    _ = _ := by unfold rayX Bend.dirX; ring

private theorem slope_strictMono {a : ℝ} (ha : a ∈ Icc 0 1) :
    StrictMonoOn (fun t ↦ rayX a t / depth t) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · exact (smooth_rayX a).continuous.continuousOn.div
      (fun t _ ↦ (hasDerivAt_depth t).continuousAt.continuousWithinAt) (fun _ h ↦ (depth_pos h).ne')
  · intro t ht
    have h := interior_subset ht
    rw [(((smooth_rayX a).differentiable (by decide) t).hasDerivAt.fun_div
      (hasDerivAt_depth t) (depth_pos h).ne').deriv]
    apply div_pos _ (sq_pos_of_pos (depth_pos h))
    linarith only [ray_det_pos ha ⟨h.1.le,h.2.le⟩]

/-- Planar polar chart with the ray parameter running from one wing to the other. -/
def polar (a : ℝ) (q : ℝ × ℝ) : Space :=
  (3/2+q.1*rayX a q.2,0,1-q.1*depth q.2)

private theorem polar_inj {a : ℝ} (ha : a ∈ Icc 0 1) {r s v w : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hv : v ∈ Icc 0 1) (hw : w ∈ Icc 0 1)
    (he : polar a (r,v) = polar a (s,w)) : r = s ∧ v = w := by
  have hx : r*rayX a v = s*rayX a w := add_left_cancel (congrArg Prod.fst he)
  have hz : r*depth v = s*depth w := sub_right_injective (b := (1:ℝ)) (congrArg (fun p : Space ↦ p.2.2) he)
  have zero (t : ℝ) : depth t = 0 ↔ t = 0 ∨ t = 1 := by
    rw [depth,mul_eq_zero,sub_eq_zero,eq_comm (b := (1:ℝ))]
  have ends : rayX a 0 = -1 ∧ rayX a 1 = 1 := by
    constructor <;> norm_num [rayX,Bend.dirX,horizontal_lower (by norm_num : (0:ℝ) ≤ 1/4),
      horizontal_upper (by norm_num : (3:ℝ)/4 ≤ 1)]
    ring
  by_cases h : depth v = 0
  · have k : depth w = 0 := (mul_eq_zero.mp (hz.symm.trans (by rw [h,mul_zero]))).resolve_left hs.ne'
    rcases (zero v).mp h with rfl | rfl <;> rcases (zero w).mp k with rfl | rfl <;>
      simp only [ends.1,ends.2,mul_neg_one,mul_one] at hx <;> constructor <;> first | rfl | linarith
  · have k : depth w ≠ 0 := fun e ↦ h ((mul_eq_zero.mp (hz.trans (by rw [e,mul_zero]))).resolve_left hr.ne')
    have interior {t : ℝ} (ht : t ∈ Icc 0 1) (hn : depth t ≠ 0) : t ∈ Ioo 0 1 :=
      ⟨ht.1.lt_of_ne (fun e ↦ hn ((zero _).mpr (.inl e.symm))),
        ht.2.lt_of_ne (fun e ↦ hn ((zero _).mpr (.inr e)))⟩
    have vw : v = w := (slope_strictMono ha).injOn (interior hv h) (interior hw k)
      ((div_eq_div_iff h k).mpr (by
        apply mul_left_cancel₀ hr.ne'
        linear_combination depth w * hx - rayX a w * hz))
    exact ⟨mul_right_cancel₀ h (vw ▸ hz),vw⟩

/-- The positive cup chart interpolating both the ray directions and radii. -/
def bendPath (a : ℝ) (p : ℝ × ℝ) : Space :=
  polar a (Bend.radial p.1*rayScale a p.2,p.2)

private theorem radial_pos {u : ℝ} (hu : u ∈ Icc 0 1) : 0 < Bend.radial u := by
  unfold Bend.radial
  linarith only [hu.1]

theorem bendPath_inj {a : ℝ} (ha : a ∈ Icc 0 1) : InjOn (bendPath a) unitSquare := by
  rintro ⟨u,v⟩ ⟨hu,hv⟩ ⟨s,w⟩ ⟨hs,hw⟩ he
  obtain ⟨eq,rfl⟩ := polar_inj ha (mul_pos (radial_pos hu) (rayScale_pos ha v))
    (mul_pos (radial_pos hs) (rayScale_pos ha w)) hv hw he
  have r := mul_right_cancel₀ (rayScale_pos ha v).ne' eq
  unfold Bend.radial at r
  exact Prod.ext (by linarith only [r]) rfl

theorem smooth_bendPath (a : ℝ) : ContDiff ℝ ∞ (bendPath a) := by
  unfold bendPath polar Bend.radial depth
  have X := smooth_rayX a
  have N := smooth_rayScale a
  fun_prop

theorem bendPath_immersion {a : ℝ} (ha : a ∈ Icc 0 1) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    Function.Injective (fderiv ℝ (bendPath a) p) := by
  let u := p.1
  let t := p.2
  let dt := ContinuousLinearMap.snd ℝ ℝ ℝ
  have rad := (hasFDerivAt_fst (𝕜 := ℝ) (F := ℝ)).const_mul (1/5:ℝ) (x := p)
  have sx := ((smooth_rayX a).differentiable (by decide) t).hasDerivAt.comp_hasFDerivAt p dt.hasFDerivAt
  have sz := (hasDerivAt_depth t).comp_hasFDerivAt p dt.hasFDerivAt
  have sn := ((smooth_rayScale a).differentiable (by decide) t).hasDerivAt.comp_hasFDerivAt p dt.hasFDerivAt
  have sr := (rad.const_add (2/5:ℝ)).mul sn
  have derivs := ((sr.mul sx).const_add (3/2:ℝ)).prodMk
    ((hasFDerivAt_const (0:ℝ) p).prodMk ((sr.mul sz).const_sub (1:ℝ)))
  apply Bend.injective_of_jacobian_pos
  rw [show fderiv ℝ (bendPath a) p = _ from derivs.fderiv]
  have det := ray_det_pos ha hp.2
  have pos := mul_pos (mul_pos (div_pos (rayScale_pos ha t) (by norm_num : (0:ℝ)<5))
    (mul_pos (radial_pos hp.1) (rayScale_pos ha t))) det
  convert pos using 1
  norm_num [orientedVolume,dt,u,t,Bend.radial,add_apply,smul_apply,neg_apply]
  ring

/-- The full square stays embedded throughout the interpolation. -/
def bendRectangle (a : ℝ) (ha : a ∈ Icc 0 1) : Rectangle where
  param := bendPath a
  smooth := smooth_bendPath a
  immersion _ := bendPath_immersion ha
  embedding := bendPath_inj ha

theorem bendPath_zero (p : ℝ × ℝ) : bendPath 0 p = point 1 1 p := by
  simp [bendPath,polar,point,rayX,rayScale]

theorem bendPath_one (p : ℝ × ℝ) : bendPath 1 p = Bend.param 1 1 p := by
  simp [bendPath,polar,Bend.param,rayX,rayScale,Bend.scale,Bend.inverseWidth,depth,Bend.dirZ,div_eq_mul_inv]
  ring

end

end Turaev94.RibbonGraphs.QuadraticBend
