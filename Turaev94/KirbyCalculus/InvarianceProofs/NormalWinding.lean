/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnulusCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Winding of a smooth transverse vector field

In the normal plane of the directed core, a nonvanishing periodic vector
has a smooth lifted angle. Its change over one period is a single fixed
integer multiple of a turn. Interpolation of the lifted angle and its positive
length gives a periodic homotopy through nonzero normal vectors.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Real Function Set Topology
open scoped ContDiff

/-- Polar coordinates lifted to the line for a smooth nonzero periodic vector.
The integer records the winding relative to the chosen ordered normal basis. -/
theorem exists_smooth_lifted_arg (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z) (ne : ∀ t, z t ≠ 0)
    (per : Periodic z (2*π)) :
    ∃ (k : ℤ) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ ∧
      (∀ t, θ (t+2*π) = θ t + 2*π*k) ∧
      ∀ t, ‖z t‖ * cos (θ t) = (z t).re ∧ ‖z t‖ * sin (θ t) = (z t).im := by
  let arg (s : ℝ) : Real.Angle := (z s).arg
  have ca : Continuous arg := continuous_iff_continuousAt.mpr (fun s ↦
    (Complex.continuousAt_arg_coe_angle (ne s)).comp hz.continuous.continuousAt)
  let base : C(ℝ,Real.Angle) := ⟨arg,ca⟩
  obtain ⟨θ,⟨_,lift⟩,_⟩ := (AddCircle.isCoveringMap_coe (2*π)).existsUnique_continuousMap_lifts
    base 0 (z 0).arg rfl
  have angle (s : ℝ) : (θ s : Real.Angle) = arg s := congrFun lift s
  have coords (t) : cos (θ t) = (z t).re / ‖z t‖ ∧ sin (θ t) = (z t).im / ‖z t‖ :=
    ⟨(congrArg Real.Angle.cos (angle t)).trans (Complex.cos_arg (ne t)),
      (congrArg Real.Angle.sin (angle t)).trans (Complex.sin_arg _)⟩
  have sm : ContDiff ℝ ∞ θ := contDiff_iff_contDiffAt.mpr fun s ↦ by
    by_cases c : cos (θ s) = 0
    · apply RegularSpatialLoop.contDiffAt_of_coordinate
        ((Complex.reCLM.contDiff.comp hz).div (hz.norm ℝ ne) (fun t ↦ norm_ne_zero_iff.mpr (ne t)))
        Real.contDiff_cos θ.continuous (fun t ↦ (coords t).1)
      rw [Real.deriv_cos,neg_ne_zero]
      intro hs
      simpa [hs,c] using Real.sin_sq_add_cos_sq (θ s)
    · apply RegularSpatialLoop.contDiffAt_of_coordinate
        ((Complex.imCLM.contDiff.comp hz).div (hz.norm ℝ ne) (fun t ↦ norm_ne_zero_iff.mpr (ne t)))
        Real.contDiff_sin θ.continuous (fun t ↦ (coords t).2)
      rwa [Real.deriv_sin]
  have period (t : ℝ) : (θ (t+2*π) : Real.Angle) = θ t := by rw [angle,angle]; simp [arg,per t]
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (period 0)
  let a (t : ℝ) := θ (t+2*π)
  let b (t : ℝ) := θ t + 2*π*k
  have agree : (fun t ↦ (a t : Real.Angle)) = fun t ↦ (b t : Real.Angle) := funext fun t ↦
    (period t).trans (Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨k,by dsimp [b]; ring⟩).symm
  have same : a = b := (AddCircle.isCoveringMap_coe (2*π)).eq_of_comp_eq
    (θ.continuous.comp (continuous_id.add continuous_const)) (θ.continuous.add continuous_const)
    agree 0 (by dsimp [a,b]; linarith)
  exact ⟨k,θ,sm,congrFun same,fun t ↦ by rw [(coords t).1,(coords t).2]; field_simp [ne t]; trivial⟩

/-- Deform a nonvanishing normal-plane vector to the unit vector with the same
integer winding. The homotopy is smooth in both variables and periodic at all times. -/
theorem exists_homotopy_normal_winding (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z) (ne : ∀ t, z t ≠ 0)
    (per : Periodic z (2*π)) :
    ∃ (k : ℤ) (H : ℝ × ℝ → ℂ), ContDiff ℝ ∞ H ∧
      (∀ u, Periodic (fun t ↦ H (u,t)) (2*π)) ∧
      (∀ t, H (0,t) = z t) ∧ (∀ t, H (1,t) = ⟨cos (k*t),sin (k*t)⟩) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H (u,t) ≠ 0 := by
  obtain ⟨k,θ,smooth,period,polar⟩ := exists_smooth_lifted_arg z hz ne per
  let arg (p : ℝ × ℝ) := (1-p.1)*θ p.2 + p.1*(k*p.2)
  let mag (p : ℝ × ℝ) := (1-p.1)*‖z p.2‖ + p.1
  let H (p : ℝ × ℝ) : ℂ := ⟨mag p * cos (arg p),mag p * sin (arg p)⟩
  have sm : ContDiff ℝ ∞ mag := ((contDiff_const.sub contDiff_fst).mul ((hz.norm ℝ ne).comp contDiff_snd)).add contDiff_fst
  have sa : ContDiff ℝ ∞ arg := ((contDiff_const.sub contDiff_fst).mul (smooth.comp contDiff_snd)).add
    (contDiff_fst.mul (contDiff_const.mul contDiff_snd))
  have shifted (u t) : arg (u,t+2*π) = arg (u,t) + k*(2*π) := by dsimp [arg]; rw [period]; ring
  refine ⟨k,H,Complex.equivRealProdCLM.symm.contDiff.comp
    ((sm.mul (Real.contDiff_cos.comp sa)).prodMk (sm.mul (Real.contDiff_sin.comp sa))),?_,?_,?_,?_⟩
  · intro u t
    simp [H,mag,per t,shifted,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]
  · intro t
    exact Complex.ext (by simpa [H,mag,arg] using (polar t).1) (by simpa [H,mag,arg] using (polar t).2)
  · intro t
    simp [H,mag,arg]
  · intro u hu t he
    have pos : 0 < mag (u,t) := by
      by_cases at0 : u = 0
      · simpa [mag,at0] using norm_pos_iff.mpr (ne t)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) (norm_nonneg _))
          (lt_of_le_of_ne hu.1 (Ne.symm at0))
    have hc : mag (u,t)*cos (arg (u,t)) = 0 := congrArg Complex.re he
    have hs : mag (u,t)*sin (arg (u,t)) = 0 := congrArg Complex.im he
    rw [mul_eq_zero] at hc hs
    simpa [hc.resolve_left pos.ne',hs.resolve_left pos.ne'] using Real.sin_sq_add_cos_sq (arg (u,t))

end Turaev94.KirbyCalculus
