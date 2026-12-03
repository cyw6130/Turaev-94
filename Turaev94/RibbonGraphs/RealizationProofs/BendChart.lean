/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Bend
public import Turaev94.RibbonGraphs.RealizationProofs.CrossingGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A blackboard bend with quadratic core height

The horizontal direction is constant on each end collar. Its sign agrees with the
derivative of the quadratic height on either side of the midpoint. The resulting
positive Jacobian gives an immersion, and the strictly ordered radial directions
give injectivity on the full band.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.QuadraticBend

open Set
open scoped ContDiff

noncomputable section

def horizontal (t : ℝ) := 2*crossingTime t - 1

def depth (t : ℝ) := t*(1-t)

theorem smooth_horizontal : ContDiff ℝ ∞ horizontal :=
  (contDiff_const.mul contDiff_crossingTime).sub contDiff_const

theorem horizontal_monotone : Monotone horizontal := by
  intro x y h
  have ht := Real.smoothTransition.monotone (show 2*x-1/2 ≤ 2*y-1/2 by linarith)
  change 2*Real.smoothTransition _-1 ≤ 2*Real.smoothTransition _-1
  linarith

theorem horizontal_eq_zero_iff (t : ℝ) : horizontal t = 0 ↔ t = 1/2 := by
  rw [← crossingTime_eq_half_iff]
  unfold horizontal
  constructor <;> intro h <;> linarith

theorem hasDerivAt_horizontal_half : HasDerivAt horizontal 8 (1/2) := by
  have h := (hasDerivAt_crossingTime_half.const_mul 2).sub_const 1
  rw [show (2:ℝ)*4 = 8 by norm_num] at h
  exact h

theorem hasDerivAt_depth (t : ℝ) : HasDerivAt depth (1-2*t) t := by
  have h := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)
  convert h using 1
  · rfl
  · change 1-2*t = 1*(1-t)+t*(-1)
    ring

theorem depth_pos {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < depth t := mul_pos ht.1 (sub_pos.mpr ht.2)

/-- Determinant of the radial direction and its derivative in the picture plane. -/
theorem determinant_pos {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < horizontal t * (2*t-1) + deriv horizontal t * depth t := by
  have hm := (horizontal_eq_zero_iff _).mpr rfl
  have hd : 0 ≤ deriv horizontal t * depth t :=
    mul_nonneg horizontal_monotone.deriv_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  rcases lt_trichotomy t (1/2) with h | rfl | h
  · have hx := horizontal_monotone h.le
    rw [hm] at hx
    have hn : horizontal t < 0 := hx.lt_of_ne (fun he ↦ h.ne ((horizontal_eq_zero_iff _).mp he))
    exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg hn (by linarith)) hd
  · rw [hasDerivAt_horizontal_half.deriv, hm]
    norm_num [depth]
  · have hx := horizontal_monotone h.le
    rw [hm] at hx
    have hn : 0 < horizontal t := hx.lt_of_ne (fun he ↦ h.ne ((horizontal_eq_zero_iff _).mp he.symm).symm)
    exact add_pos_of_pos_of_nonneg (mul_pos hn (by linarith)) hd

theorem strictMonoOn_slope : StrictMonoOn (fun t ↦ horizontal t / depth t) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · exact smooth_horizontal.continuous.continuousOn.div
      (fun x _ ↦ (hasDerivAt_depth x).continuousAt.continuousWithinAt) (fun _ h ↦ (depth_pos h).ne')
  · intro t ht
    have h := interior_subset ht
    have hs := (smooth_horizontal.differentiable (by decide) t).hasDerivAt.fun_div
      (hasDerivAt_depth t) (depth_pos h).ne'
    rw [hs.deriv]
    apply div_pos _ (sq_pos_of_pos (depth_pos h))
    linarith only [determinant_pos (t := t) ⟨h.1.le, h.2.le⟩]

/-- The bend, with sign and vertical offset allowing a half-turn to form the cap. -/
def point (f z : ℝ) (p : ℝ × ℝ) : Space :=
  (3/2 + f*Bend.radial p.1*horizontal p.2, 0, z - f*Bend.radial p.1*depth p.2)

theorem smooth_point (f z : ℝ) : ContDiff ℝ ∞ (point f z) := by
  unfold point Bend.radial depth
  have hh := smooth_horizontal
  fun_prop

theorem injectiveOn_point {f z : ℝ} (hf : f ≠ 0) : InjOn (point f z) unitSquare := by
  rintro ⟨s,t⟩ ⟨hs,ht⟩ ⟨v,w⟩ ⟨hv,hw⟩ he
  have hx := congrArg Prod.fst he
  have hz := congrArg (fun p : Space ↦ p.2.2) he
  change 3/2 + f*Bend.radial s*horizontal t = 3/2 + f*Bend.radial v*horizontal w at hx
  change z - f*Bend.radial s*depth t = z - f*Bend.radial v*depth w at hz
  rw [add_right_inj, mul_assoc, mul_assoc, mul_right_inj' hf] at hx
  rw [sub_right_inj, mul_assoc, mul_assoc, mul_right_inj' hf] at hz
  have pos {s : ℝ} (h : s ∈ Icc 0 1) : 0 < Bend.radial s := by unfold Bend.radial; linarith [h.1]
  have zero_iff (x : ℝ) : depth x = 0 ↔ x = 0 ∨ x = 1 := by
    rw [depth, mul_eq_zero, sub_eq_zero, eq_comm (a := (1:ℝ))]
  have tw : t = w := by
    by_cases ht₀ : depth t = 0
    · have hw₀ : depth w = 0 := by
        rw [ht₀, mul_zero] at hz
        exact (mul_eq_zero.mp hz.symm).resolve_left (pos hv).ne'
      rcases (zero_iff t).mp ht₀ with rfl | rfl <;> rcases (zero_iff w).mp hw₀ with rfl | rfl
      all_goals try rfl
      all_goals
        norm_num [horizontal, crossingTime_bottom (by norm_num : (0:ℝ) ≤ 1/4),
          crossingTime_top (by norm_num : (3:ℝ)/4 ≤ 1)] at hx
        linarith [pos hs, pos hv]
    · have hw₀ : depth w ≠ 0 := fun h ↦ ht₀ ((mul_eq_zero.mp (hz.trans (by rw [h, mul_zero]))).resolve_left (pos hs).ne')
      have interior_point {x : ℝ} (h : x ∈ Icc 0 1) (ne : depth x ≠ 0) : x ∈ Ioo 0 1 :=
        ⟨h.1.lt_of_ne (fun e ↦ ne ((zero_iff _).mpr (.inl e.symm))),
         h.2.lt_of_ne (fun e ↦ ne ((zero_iff _).mpr (.inr e)))⟩
      apply strictMonoOn_slope.injOn (interior_point ht ht₀) (interior_point hw hw₀)
      apply (div_eq_div_iff ht₀ hw₀).mpr
      apply mul_left_cancel₀ (pos hs).ne'
      linear_combination depth w * hx - horizontal w * hz
  subst w
  have hr : Bend.radial s = Bend.radial v := by
    by_cases hd : depth t = 0
    · rcases (zero_iff t).mp hd with rfl | rfl <;> apply mul_right_cancel₀ _ hx <;>
        norm_num [horizontal, crossingTime_bottom (by norm_num : (0:ℝ) ≤ 1/4),
          crossingTime_top (by norm_num : (3:ℝ)/4 ≤ 1)]
    · exact mul_right_cancel₀ hd hz
  unfold Bend.radial at hr
  exact Prod.ext (by linarith) rfl

def differential (f : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] Space :=
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dt := ContinuousLinearMap.snd ℝ ℝ ℝ
  let dr := f • ((1/5:ℝ) • dx)
  let r := f*Bend.radial p.1
  (r • (deriv horizontal p.2 • dt) + horizontal p.2 • dr).prod
    ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (-(r • ((1-2*p.2) • dt) + depth p.2 • dr)))

theorem fderiv_point (f z : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (point f z) p = differential f p := by
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dt := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hr : HasFDerivAt (fun v : ℝ × ℝ ↦ Bend.radial v.1) ((1/5:ℝ) • dx) p :=
    (dx.hasFDerivAt.const_mul (1/5:ℝ)).const_add (2/5:ℝ)
  have hx := (smooth_horizontal.differentiable (by decide) p.2).hasDerivAt.comp_hasFDerivAt p dt.hasFDerivAt
  have hz := (hasDerivAt_depth p.2).comp_hasFDerivAt p dt.hasFDerivAt
  exact (((hr.const_mul f).mul hx).const_add (3/2:ℝ) |>.prodMk
    ((hasFDerivAt_const (0:ℝ) p).prodMk (((hr.const_mul f).mul hz).const_sub z))).fderiv

theorem jacobian_pos {f z : ℝ} (hf : f ≠ 0) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    0 < orientedVolume (fderiv ℝ (point f z) p (1,0)) (fderiv ℝ (point f z) p (0,1)) (0,-1,0) := by
  rw [fderiv_point]
  have hr : 0 < Bend.radial p.1 := by unfold Bend.radial; linarith [hp.1.1]
  have he : orientedVolume (differential f p (1,0)) (differential f p (0,1)) (0,-1,0) =
      f^2 * Bend.radial p.1 / 5 * (horizontal p.2*(2*p.2-1) + deriv horizontal p.2*depth p.2) := by
    norm_num [differential, orientedVolume]
    ring
  rw [he]
  exact mul_pos (div_pos (mul_pos (sq_pos_of_ne_zero hf) hr) (by norm_num)) (determinant_pos hp.2)

def band (f z : ℝ) (hf : f ≠ 0) (dir : Base) : Band where
  param := point f z
  smooth := smooth_point f z
  immersion _ hp := Bend.injective_of_jacobian_pos _ (jacobian_pos hf hp)
  embedding := injectiveOn_point hf
  start := dir

end

end Turaev94.RibbonGraphs.QuadraticBend
