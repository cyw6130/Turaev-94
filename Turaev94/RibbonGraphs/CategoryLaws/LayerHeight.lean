/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.IdentityHeight
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Rebracketing height while preserving the seams of all three layers

A one-sided smooth ramp changes slope just below each seam. The height
map takes both seam planes to their exact new positions and is affine
except in the original top collars of the bottom and middle graphs.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

/-- A smooth height interpolant for the two parenthesizations of a triple stack. -/
theorem exists_layer_height {d : ℝ} (hd : 0 < d) (hsmall : d < 1/4) :
    ∃ (I : AmbientIsotopy) (f : ℝ → ℝ), (∀ p : Space, I.endpoint p = (p.1,p.2.1,f p.2.2)) ∧
      ContDiff ℝ ∞ f ∧ (∀ z, 0 < deriv f z) ∧ StrictMono f ∧ Surjective f ∧ f (1/4) = 1/2 ∧ f (1/2) = 3/4 ∧
      (∀ z, z ≤ 1/4-d → f z = 2*z) ∧ (∀ z ∈ Icc (1/4) (1/2-d), f z = z+1/4) ∧
      (∀ z, 1/2 ≤ z → f z = z/2+1/2) := by
  let θ (u : ℝ) := (Real.smoothTransition (u/d) : ℝ)
  let R (u : ℝ) := u*θ u
  have smooth : ContDiff ℝ ∞ R := by dsimp [R,θ]; fun_prop
  have zero (u : ℝ) (h : u ≤ 0) : R u = 0 := by
    simp [R,θ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hd.le)]
  have same (u : ℝ) (h : d ≤ u) : R u = u := by
    simp [R,θ,Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr h)]
  have mono : Monotone R := by
    intro x y xy
    rcases le_total y 0 with neg|pos
    · rw [zero _ (xy.trans neg),zero _ neg]
    rcases le_total x 0 with neg|pos'
    · rw [zero _ neg]
      exact mul_nonneg pos (Real.smoothTransition.nonneg _)
    exact mul_le_mul xy (Real.smoothTransition.monotone (div_le_div_of_nonneg_right xy hd.le))
      (Real.smoothTransition.nonneg _) pos
  let correction (z : ℝ) := -(R (1/2-z)/2) - R (1/4-z)
  let f (z : ℝ) := (z/2+1/2) + correction z
  have sc : ContDiff ℝ ∞ correction := by dsimp [correction]; fun_prop
  have sf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have cm : Monotone correction := by
    intro x y h
    dsimp only [correction]
    linarith [mono (sub_le_sub_left h (1/2)),mono (sub_le_sub_left h (1/4))]
  have pos (z) : 0 < deriv f z := by
    have h := (((hasDerivAt_id z).div_const 2).add_const (1/2)).add ((sc.differentiable (by decide) z).hasDerivAt)
    rw [show deriv f z = _ from h.deriv]
    linarith [(show 0 ≤ deriv correction z from cm.deriv_nonneg)]
  have first (z) (h : z ≤ 1/4-d) : f z = 2*z := by
    dsimp only [f,correction]; rw [same _ (by linarith),same _ (by linarith)]; ring
  have middle (z) (h : z ∈ Icc (1/4) (1/2-d)) : f z = z+1/4 := by
    dsimp only [f,correction]; rw [same _ (by linarith [h.2]),zero _ (by linarith [h.1])]; ring
  have last (z) (h : 1/2 ≤ z) : f z = z/2+1/2 := by
    dsimp only [f,correction]; rw [zero _ (by linarith),zero _ (by linarith)]; ring
  have surj : Surjective f := by
    intro y
    let a := min 0 (y/2)
    let b := max 1 (2*y)
    have h₀ : a ≤ 0 := min_le_left .. 
    have h₁ : 1 ≤ b := le_max_left ..
    have ha : f a ≤ y := by rw [first _ (by linarith)]; linarith [min_le_right (0:ℝ) (y/2)]
    have hb : y ≤ f b := by rw [last _ (by linarith)]; linarith [le_max_right (1:ℝ) (2*y)]
    obtain ⟨z,_,he⟩ := intermediate_value_Icc (show a ≤ b by linarith) sf.continuous.continuousOn (show y ∈ Icc (f a) (f b) from ⟨ha,hb⟩)
    exact ⟨z,he⟩
  obtain ⟨I,hI⟩ := exists_height_isotopy_endpoint f sf pos surj
    (by rw [first _ (by linarith)]; ring) (by rw [last _ (by norm_num)]; ring)
  exact ⟨I,f,hI,sf,pos,strictMono_of_deriv_pos pos,surj,by rw [middle _ ⟨le_rfl,by linarith⟩]; ring,
    by rw [last _ le_rfl]; ring,first,middle,last⟩

end Turaev94.RibbonGraphs

