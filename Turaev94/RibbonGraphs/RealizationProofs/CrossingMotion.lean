/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Crossing
import Mathlib.Tactic.FunProp

/-!
# A smooth family of plane diffeomorphisms drawing an elementary crossing

Separate the original two intervals in depth, slide them horizontally, and adjust the
depth of the right-hand interval to its prescribed parabolic displacement. Close to the
two endpoints the intervals are horizontally separated, allowing the depth separation to
be removed by translation. The scale in the depth coordinate stays positive at every time.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Crossing

open Set
open scoped ContDiff

noncomputable section

/-- This cutoff distinguishes the two separated horizontal intervals. -/
def sideMask (x : ℝ) := (Real.smoothTransition (2*x-5/2) : ℝ)

theorem sideMask_zero {x : ℝ} (hx : x ≤ 5/4) : sideMask x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem sideMask_one {x : ℝ} (hx : 7/4 ≤ x) : sideMask x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def lowerSlack (u : ℝ) := (1+2*u^2) * Real.smoothTransition (1-8*u)
def upperSlack (u : ℝ) := (1+2*u^2) * Real.smoothTransition (8*u-7)

def depthScale (u : ℝ) := u*(1-u) + lowerSlack u + upperSlack u

theorem depthScale_pos (u : ℝ) : 0 < depthScale u := by
  unfold depthScale lowerSlack upperSlack
  have hl := Real.smoothTransition.nonneg (1-8*u)
  have hr := Real.smoothTransition.nonneg (8*u-7)
  rcases le_or_gt u 0 with h | h
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 1-8*u by linarith), mul_one]
    nlinarith [mul_nonneg (show 0 ≤ 1+2*u^2 by positivity) hr,sq_nonneg (u+1/2)]
  rcases le_or_gt 1 u with h' | h'
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 8*u-7 by linarith), mul_one]
    nlinarith [mul_nonneg (show 0 ≤ 1+2*u^2 by positivity) hl,sq_nonneg u]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr h'))
    (mul_nonneg (by positivity) hl)) (mul_nonneg (by positivity) hr)

/-- Terminal depth correction after the horizontal slide. -/
def depthCorrection (d u x : ℝ) :=
  -d * (lowerSlack u * sideMask x + upperSlack u * (1-sideMask x))

def slideX (d u y : ℝ) := u*(1-2*(Real.smoothTransition (y/d) : ℝ))

/-- The family drawing the two intervals of a crossing, in horizontal and depth coordinates. -/
def motion (d u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y := p.2 + d * sideMask p.1
  let x := p.1 + slideX d u y
  (x,depthScale u*y + depthCorrection d u x)

/-- Explicit inverse, undoing the depth correction, horizontal slide and initial translation. -/
def motionInv (d u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y := (p.2-depthCorrection d u p.1) / depthScale u
  let x := p.1-slideX d u y
  (x,y-d*sideMask x)

theorem motion_leftInverse (d u : ℝ) : Function.LeftInverse (motionInv d u) (motion d u) := by
  intro p
  simp [motion,motionInv,(depthScale_pos u).ne']

theorem motion_rightInverse (d u : ℝ) : Function.RightInverse (motionInv d u) (motion d u) := by
  intro p
  simp only [motion,motionInv,sub_add_cancel]
  apply Prod.ext
  · simp
  · change depthScale u * ((p.2-depthCorrection d u p.1)/depthScale u) + depthCorrection d u p.1 = p.2
    field_simp [(depthScale_pos u).ne']
    ring

theorem motion_zero (d : ℝ) (p : ℝ × ℝ) : motion d 0 p = p := by
  simp [motion,slideX,depthCorrection,depthScale,lowerSlack,upperSlack,
    Real.smoothTransition.zero_of_nonpos (show (-7:ℝ) ≤ 0 by norm_num)]

@[fun_prop] theorem contDiff_motion (d : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ motion d p.1 p.2) := by
  unfold motion slideX depthCorrection depthScale lowerSlack upperSlack sideMask
  fun_prop

@[fun_prop] theorem contDiff_motionInv (d : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ motionInv d p.1 p.2) := by
  have hs : ContDiff ℝ ∞ depthScale := by unfold depthScale lowerSlack upperSlack; fun_prop
  unfold motionInv slideX depthCorrection lowerSlack upperSlack sideMask
  fun_prop (disch := first | exact fun x ↦ (depthScale_pos _).ne' | exact (depthScale_pos _).ne')

private theorem low_zero {u : ℝ} (h : 1/8 ≤ u) : lowerSlack u = 0 := by
  rw [lowerSlack,Real.smoothTransition.zero_of_nonpos (show 1-8*u ≤ 0 by linarith), mul_zero]

private theorem high_zero {u : ℝ} (h : u ≤ 7/8) : upperSlack u = 0 := by
  rw [upperSlack,Real.smoothTransition.zero_of_nonpos (show 8*u-7 ≤ 0 by linarith), mul_zero]

/-- Exact action on every point, including both edges, of the initially left ribbon. -/
theorem motion_left (d : ℝ) {u x : ℝ} (hx : x ∈ Icc (9/10) (11/10)) :
    motion d u (x,0) = (x+u,0) := by
  have h₀ : sideMask x = 0 := sideMask_zero (by linarith [hx.2])
  have hl : lowerSlack u * sideMask (x+u) = 0 := by
    rcases le_or_gt (1/8) u with h|h
    · rw [low_zero h,zero_mul]
    · rw [sideMask_zero (by linarith [hx.2]),mul_zero]
  have hr : upperSlack u * (1-sideMask (x+u)) = 0 := by
    rcases le_or_gt u (7/8) with h|h
    · rw [high_zero h,zero_mul]
    · rw [sideMask_one (by linarith [hx.1]),sub_self,mul_zero]
  simp [motion,slideX,h₀,depthCorrection,hl,hr]

/-- Exact action on the initially right ribbon at every nonzero signed depth. -/
theorem motion_right {d : ℝ} (hd : d ≠ 0) {u x : ℝ} (hx : x ∈ Icc (19/10) (21/10)) :
    motion d u (x,0) = (x-u,d*u*(1-u)) := by
  have h₀ : sideMask x = 1 := sideMask_one (by linarith [hx.1])
  have hl : lowerSlack u * sideMask (x-u) = lowerSlack u := by
    rcases le_or_gt (1/8) u with h|h
    · rw [low_zero h,zero_mul]
    · rw [sideMask_one (by linarith [hx.1]),mul_one]
  have hr : upperSlack u * (1-sideMask (x-u)) = upperSlack u := by
    rcases le_or_gt u (7/8) with h|h
    · rw [high_zero h,zero_mul]
    · rw [sideMask_zero (by linarith [hx.2]),sub_zero,mul_one]
  simp only [motion,slideX,h₀,mul_one,zero_add,div_self hd,Real.smoothTransition.one,
    mul_one, show (1:ℝ)-2 = -1 by norm_num, mul_neg_one,← sub_eq_add_neg]
  rw [depthCorrection,hl,hr,depthScale]
  congr 1
  ring

end

end Turaev94.RibbonGraphs.Crossing
