/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BraidStrips
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Three horizontal bands at a Reidemeister III move

The two outer cores cross on the center line. In the middle of the slab their
abscissas are affine in height, and their depths are −1 and 1. A third core at
depth zero moves across their intersection. The transition to the prescribed
boundary slots takes place in two disjoint height intervals.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint

open Set
open scoped ContDiff

noncomputable section

def lower (z : ℝ) : ℝ := Real.smoothTransition (8*z-2)
def upper (z : ℝ) : ℝ := Real.smoothTransition (6-8*z)

/-- Depth separation of neighboring bands. -/
def width (z : ℝ) := lower z * upper z

/-- Abscissa of the initially left core, relative to the middle slot. -/
def axis (z : ℝ) := lower z - upper z + width z * (4*z-2)

theorem contDiff_width : ContDiff ℝ ∞ width := by unfold width lower upper; fun_prop
theorem contDiff_axis : ContDiff ℝ ∞ axis := by unfold axis width lower upper; fun_prop

theorem width_mem (z : ℝ) : width z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
   (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
     (Real.smoothTransition.nonneg _)).trans
       (by rw [one_mul]; exact Real.smoothTransition.le_one _)⟩

theorem bottom {z : ℝ} (hz : z ≤ 1/4) : width z = 0 ∧ axis z = -1 := by
  have hl : lower z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hu : upper z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [axis,width,hl,hu]

theorem top {z : ℝ} (hz : 3/4 ≤ z) : width z = 0 ∧ axis z = 1 := by
  have hl : lower z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hu : upper z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [axis,width,hl,hu]

theorem middle {z : ℝ} (hz : z ∈ Icc (3/8 : ℝ) (5/8)) :
    width z = 1 ∧ axis z = 4*z-2 := by
  have hl : lower z = 1 := Real.smoothTransition.one_of_one_le (by linarith [hz.1])
  have hu : upper z = 1 := Real.smoothTransition.one_of_one_le (by linarith [hz.2])
  simp [axis,width,hl,hu]

theorem axis_le_of_low {z : ℝ} (hz : z ≤ 3/8) : axis z ≤ -1/2 := by
  have hu : upper z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [axis,width,hu,mul_one]
  have hlo : 0 ≤ lower z := Real.smoothTransition.nonneg _
  have hhi : lower z ≤ 1 := Real.smoothTransition.le_one _
  nlinarith only [mul_nonneg hlo (show 0 ≤ 3/8-z by linarith), hhi]

theorem le_axis_of_high {z : ℝ} (hz : 5/8 ≤ z) : 1/2 ≤ axis z := by
  have hl : lower z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [axis,width,hl,one_mul]
  have hlo : 0 ≤ upper z := Real.smoothTransition.nonneg _
  have hhi : upper z ≤ 1 := Real.smoothTransition.le_one _
  nlinarith only [mul_nonneg hlo (show 0 ≤ z-5/8 by linarith), hhi]

private theorem axis_of_width_zero {z : ℝ} (hw : width z = 0) :
    axis z = -1 ∨ axis z = 1 := by
  obtain hl | hu := mul_eq_zero.mp hw
  · have hz : 8*z-2 ≤ 0 := Real.smoothTransition.zero_iff_nonpos.mp hl
    exact Or.inl (bottom (by linarith)).2
  · have hz : 6-8*z ≤ 0 := Real.smoothTransition.zero_iff_nonpos.mp hu
    exact Or.inr (top (by linarith)).2

/-- The middle band has displacement parameter `m`. The other two exchange slots. -/
def horizontal (m : ℝ) : Fin 3 → ℝ → ℝ
  | 0, z => 1 + axis z
  | 1, z => m * width z ^ 3
  | 2, z => -(1 + axis z)

/-- The initial left-to-right order is also the front-to-back order at a triple point. -/
def depth (i : Fin 3) (z : ℝ) := ((i.val : ℝ) - 1) * width z

theorem contDiff_horizontal (m : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (horizontal m i) := by
  fin_cases i
  · exact contDiff_const.add contDiff_axis
  · exact contDiff_const.mul (contDiff_width.pow _)
  · exact (contDiff_const.add contDiff_axis).neg

theorem contDiff_depth (i : Fin 3) : ContDiff ℝ ∞ (depth i) :=
  contDiff_const.mul contDiff_width

/-- Disjoint horizontal strips with the outside slots interchanged. -/
def strips (m : ℝ) : BraidStrips 3 where
  horizontal := horizontal m
  depth := depth
  smooth_horizontal := contDiff_horizontal m
  smooth_depth := contDiff_depth
  perm := Fin.revPerm
  collars := by
    refine ⟨1/4, by norm_num, by norm_num, ?_, ?_⟩
    · intro i z hz
      obtain ⟨hw,ha⟩ := bottom hz.2
      fin_cases i <;> norm_num [horizontal,depth,hw,ha]
    · intro i z hz
      obtain ⟨hw,ha⟩ := top (show 3/4 ≤ z by linarith [hz.1])
      fin_cases i <;> norm_num [horizontal,depth,hw,ha,Fin.revPerm,Fin.rev]
  separated := by
    intro i j hij z _ he
    have hw : width z = 0 := by
      by_contra hn
      have h := mul_right_cancel₀ hn he
      exact hij (Fin.ext (Nat.cast_injective (R := ℝ) (sub_left_inj.mp h)))
    obtain ha | ha := axis_of_width_zero hw <;> fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | norm_num [horizontal,hw,ha]

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- A colored geometric model on the two sides of I.(3.2.a), and at intermediate times. -/
def tangle (m : ℝ) (a b c : SignedColor C) : ColoredRibbonTangle C [a,b,c] [c,b,a] :=
  let colors : Fin 3 → SignedColor C := ![a,b,c]
  ⟨{ surface := (strips m).surface (fun i ↦ strandStart (colors i))
     bandColor := fun i ↦ strandColor (colors i)
     annulusColor := Fin.elim0
     input_colors := fun i ↦ by
       change Fin 3 at i
       fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl
     output_colors := fun i ↦ by
       change Fin 3 at i
       fin_cases i <;> cases a <;> cases b <;> cases c <;> rfl
     couponColor := fun q ↦ q.elim0 }, rfl⟩

end

end Turaev94.RibbonGraphs.TriplePoint
