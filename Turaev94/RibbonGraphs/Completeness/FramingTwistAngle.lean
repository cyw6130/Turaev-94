/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.FramingAngle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The framing lift on short regular time intervals

The real angle of an immersed movie is uniformly continuous on its material
parameter square. Two blackboard samples less than π in lifted angle
apart have the same integral correction to their principal arguments.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Real Filter
open scoped Topology

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem arg_increment {a b : Circle} {x y : ℝ}
    (ha : 0 < (a : ℂ).re) (hb : 0 < (b : ℂ).re)
    (hx : Circle.exp x = a) (hy : Circle.exp y = b) (close : |y-x| < π) :
    y - x = (b : ℂ).arg - (a : ℂ).arg := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (hx.trans (Circle.exp_arg _).symm)
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (hy.trans (Circle.exp_arg _).symm)
  have A := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have B := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have bounds := abs_lt.mp close
  have same : n = m := by
    rcases lt_trichotomy n m with h | eq | h
    · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*π by positivity),
        hm,hn,A.1,B.2,bounds.1]
    · exact eq
    · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*π by positivity),
        hm,hn,A.2,B.1,bounds.2]
  rw [hm,hn,same]
  ring

/-- One time tolerance works at every material parameter. At two samples of
positive picture Jacobian the lifted increment is the principal increment,
so there is no integral turn to insert on that interval. -/
theorem exists_framing_angle_short_steps (I : AmbientIsotopy) (r : G.Strand)
    (reg : ∀ q, G.materialPictureTangent I r q ≠ 0)
    (initial : (G.strandPatch r).IsBlackboard)
    (terminal : (I.mapPatch (G.strandPatch r) (G.strandPatch_support_subset_slab r)).IsBlackboard) :
    let φ q := G.framingPhase I r q (reg q)
    ∃ (θ : C(unitInterval × unitInterval, ℝ)) (n : ℤ) (δ : ℝ), 0 < δ ∧
      (∀ q, Circle.exp (θ q) = φ q) ∧
      (∀ s, θ (0,s) = (φ (0,s) : ℂ).arg ∧ θ (1,s) = (φ (1,s) : ℂ).arg + n*(2*π)) ∧
      (∀ i : Fin G.annuli, r = .inr i → ∀ t, θ (t,0) = θ (t,1)) ∧
      ∀ t u : unitInterval, dist t u < δ → ∀ s,
        |θ (u,s) - θ (t,s)| < π / 4 ∧
        (0 < (G.framingCoefficient I r (t,s)).re → 0 < (G.framingCoefficient I r (u,s)).re →
          θ (u,s) - θ (t,s) = (φ (u,s) : ℂ).arg - (φ (t,s) : ℂ).arg) := by
  intro φ
  obtain ⟨θ,n,lift,start,finish,seam⟩ := G.exists_framing_angle I r reg initial terminal
  obtain ⟨δ,hδ,uniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous θ.continuous) (π/4) (by positivity)
  refine ⟨θ,n,δ,hδ,lift,fun s ↦ ⟨start s,finish s⟩,seam,?_⟩
  intro t u close s
  have near := uniform (a := (u,s)) (b := (t,s)) (by rwa [dist_prod_same_right,dist_comm])
  rw [Real.dist_eq] at near
  have pos (q) (hq : 0 < (G.framingCoefficient I r q).re) : 0 < (φ q : ℂ).re := by
    change 0 < ((‖G.framingCoefficient I r q‖ : ℂ)⁻¹ * _).re
    rw [← Complex.ofReal_inv,Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (G.framingCoefficient_ne_zero I r q (reg q)))) hq
  exact ⟨near,fun ht hu ↦ arg_increment (pos _ ht) (pos _ hu) (lift _) (lift _)
    (by linarith only [near,Real.pi_pos])⟩

end Turaev94.RibbonGraphs.RibbonSurface
