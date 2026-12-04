/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistLevels
public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.RealizationProofs.SlicedLateral
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Blackboard charts for the orbital factor

All tail sections are horizontal translations of a straight ribbon. The
coordinate formulas on the closed parameter square determine the differential
even at an edge, so all signed cores have height velocity one.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.BundleTwist

open Set CategoryTheory Twist StandardProjection

def turns : CrossingSign → ℤ
  | .pos => 1
  | .neg => -1

abbrev orbitalSurface {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (i : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) := (orbit (turns i) a s).val

def xShift (k : ℕ) (j : Fin (k+1)) (z : ℝ) := if j = 0 then 0 else - advance k z

def yShift (k : ℕ) (i : CrossingSign) (j : Fin (k+1)) (z : ℝ) :=
  if j = 0 then 0 else offset k * ((turns i : ℤ) : ℝ) * Real.sin (angle 1 z)

theorem smooth_xShift (k : ℕ) (j : Fin (k+1)) : ContDiff ℝ (⊤ : ℕ∞) (xShift k j) := by
  unfold xShift
  by_cases h : j = 0
  · simp only [ite_eq_left h]; exact contDiff_const
  · simp only [ite_eq_right h]; exact (smooth_advance k).neg

theorem smooth_yShift (k : ℕ) (i : CrossingSign) (j : Fin (k+1)) : ContDiff ℝ (⊤ : ℕ∞) (yShift k i j) := by
  unfold yShift
  by_cases h : j = 0
  · simp only [ite_eq_left h]; exact contDiff_const
  · simp only [ite_eq_right h]; exact contDiff_const.mul (Real.contDiff_sin.comp (smooth_angle 1))

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (i : CrossingSign) (a : SignedColor C) (s : List (SignedColor C))

theorem orbital_chart (j : Fin (s.length+1)) :
    EqOn ((orbitalSurface i a s).surface.band j).param (shiftedParam j (xShift _ j) (yShift _ i j)) unitSquare := by
  rintro ⟨u,z⟩ hp
  rw [shiftedParam_apply]
  induction j using Fin.cases with
  | zero =>
    rw [orbit_head (turns i) a s hp]
    simp [atHeight,xShift,yShift,radius]
    ring
  | succ j =>
    rw [orbit_tail (turns i) a s j hp]
    have neg : angle (-1) z = -angle 1 z := by simp [angle]
    have parts (θ : ℝ) : (phase θ).re = Real.cos θ ∧ (phase θ).im = Real.sin θ :=
      ⟨Complex.exp_ofReal_mul_I_re _,Complex.exp_ofReal_mul_I_im _⟩
    cases i <;> simp [turns,atHeight,xShift,yShift,advance,Complex.mul_re,Complex.mul_im,
      (parts _).1,(parts _).2,neg,radius] <;> constructor <;> ring

theorem orbital_blackboard (j : Fin (s.length+1)) : ((orbitalSurface i a s).surface.band j).IsBlackboard := by
  intro p hp
  let B := (orbitalSurface i a s).surface.band j
  have eq := fderivWithin_congr' (𝕜 := ℝ) (orbital_chart i a s j) hp
  have unique : UniqueDiffWithinAt ℝ unitSquare p :=
    (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) p hp
  have ds := shiftedParam_fderiv j (smooth_xShift _ j) (smooth_yShift _ i j) p
  have smooth : ContDiff ℝ (⊤ : ℕ∞) (shiftedParam j (xShift _ j) (yShift _ i j)) :=
    (shiftedBand j .bottom _ _ (smooth_xShift _ j) (smooth_yShift _ i j)).smooth
  rw [fderivWithin_eq_fderiv unique (B.smooth.differentiable (by decide) p),
    fderivWithin_eq_fderiv unique (smooth.differentiable (by decide) p),ds] at eq
  rw [eq]
  norm_num [pictureArea,picture,verticalLinear,shiftLinear]

def point (j : Fin (s.length+1)) (u : Icc (0:ℝ) 1) : (orbitalSurface i a s).surface.CorePoint := ⟨.inl j,u⟩

theorem all_points (p : (orbitalSurface i a s).surface.CorePoint) :
    ∃ (j : Fin (s.length+1)) (u : Icc (0:ℝ) 1), p = point i a s j u := by
  obtain ⟨j|j,u⟩ := p
  · exact ⟨j,u,rfl⟩
  · exact j.elim0

private theorem center_eq (j : Fin (s.length+1)) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (orbitalSurface i a s).surface.coreCurve (.inl j) z = (j.val+1+xShift _ j z,yShift _ i j z,z) := by
  change ((orbitalSurface i a s).surface.band j).param (1/2,z) = _
  rw [orbital_chart i a s j (show ((1/2:ℝ),z) ∈ unitSquare from ⟨by constructor <;> norm_num,hz⟩),shiftedParam_apply]
  congr 2
  ring

theorem point_location (j : Fin (s.length+1)) (u : Icc (0:ℝ) 1) :
    (orbitalSurface i a s).surface.location (point i a s j u) = (j.val+1+xShift _ j u.val,u.val) :=
  congrArg picture (center_eq i a s j u.property)

theorem point_depth (j : Fin (s.length+1)) (u : Icc (0:ℝ) 1) :
    (orbitalSurface i a s).surface.depthCoord (point i a s j u) = yShift _ i j u.val :=
  congrArg (fun p : Space ↦ p.2.1) (center_eq i a s j u.property)

theorem point_tangent (j : Fin (s.length+1)) (u : Icc (0:ℝ) 1) :
    (orbitalSurface i a s).surface.tangent (point i a s j u) = (deriv (xShift _ j) u.val,1) := by
  let S := (orbitalSurface i a s).surface
  have germ : EqOn (S.projectedCore (.inl j)) (fun z ↦ (j.val+1+xShift _ j z,z)) (Icc (0:ℝ) 1) :=
    fun _ h ↦ congrArg picture (center_eq i a s j h)
  have hd := derivWithin_congr germ (germ u.property)
  have unique := uniqueDiffOn_Icc_zero_one u.val u.property
  have dd := ((smooth_xShift _ j).differentiable (by decide) u.val).hasDerivAt
  have hpair := (dd.const_add (j.val+1 : ℝ)).prodMk (hasDerivAt_id u.val)
  exact (((S.smooth_projectedCore _).differentiable (by decide) _).hasDerivAt.hasDerivWithinAt.derivWithin unique).symm.trans
    (hd.trans (hpair.hasDerivWithinAt.derivWithin unique))

theorem tangent_height (p : (orbitalSurface i a s).surface.CorePoint) : ((orbitalSurface i a s).surface.tangent p).2 = 1 := by
  obtain ⟨j,u,rfl⟩ := all_points i a s p
  rw [point_tangent]

theorem color_point (j : Fin (s.length+1)) (u : Icc (0:ℝ) 1) (reg) :
    regularColor (orbitalSurface i a s) (point i a s j u) reg = (a::s)[j] := by
  unfold regularColor
  rw [tangent_height]
  change (if 0 < (if strandStart (a::s)[j] = .bottom then (1:ℝ) else -1) * 1 then
    SignedColor.up (RibbonGraphs.strandColor (a::s)[j]) else .down (RibbonGraphs.strandColor (a::s)[j])) = _
  cases (a::s)[j] <;> norm_num [strandStart,RibbonGraphs.strandColor]

end Turaev94.RibbonGraphs.BundleTwist
