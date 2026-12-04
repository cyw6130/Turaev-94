/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.ApproxReadingCup
public import Turaev94.RibbonGraphs.Completeness.ApproxReadingMorse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Removing the horizontal chord of the sliced quadratic cup

On every uniform mesh with at least three chords, heights can be perturbed
away from the two quarter collars so that the whole rounded height has just
one critical point. The construction applies also to meshes with a symmetric
middle chord, and allows any prescribed positive tolerance.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.QuadraticBend

open CategoryTheory Set RoundedMesh
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Perturbing the sample heights of the actual cup retains its two collars'
knot data and gives exactly one nondegenerate height minimum. -/
theorem exists_perturbed_cup_unique_minimum (V : C) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let M := unitMesh n
    let f := (coloredCup V).val.surface.heightFunction (.inl (0 : Fin 1))
    ∃ w : ℕ → ℝ, (∀ i, M.knot i ≤ 1/4 ∨ 3/4 ≤ M.knot i → w i = f (M.knot i)) ∧
      (∀ i, |w i-f (M.knot i)| < ε) ∧ (∀ i ≤ n, M.velocity w i ≠ 0) ∧
      ∃ x ∈ Ioo (0:ℝ) 1, 0 < deriv (deriv (M.arc w n)) x ∧
        ∀ y, deriv (M.arc w n) y = 0 ↔ y = x := by
  intro M f
  have formula : f = coreHeight 1 1 := heightFunction_eq (cup_chart V) (0 : Fin 1)
  have smooth : ContDiff ℝ ∞ f := by
    rw [formula]
    unfold coreHeight depth
    fun_prop
  have df (u : ℝ) : deriv f u = u-1/2 := by rw [formula,(coreHeight_derivative ..).deriv,one_mul]
  have step : M.step < 1/2 := by
    change 1/((n:ℝ)+1) < 1/2
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have bound : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [bound]
  let z := f ∘ M.knot
  have vel (i : ℕ) : ∃ u ∈ Ioo (M.knot i) (M.knot (i+1)), M.velocity z i = u-1/2 := by
    have lt : M.knot i < M.knot (i+1) := by rw [M.knot_succ]; linarith only [M.step_pos]
    obtain ⟨u,hu,slope⟩ := exists_deriv_eq_slope f lt smooth.continuous.continuousOn
      (smooth.differentiable (by decide)).differentiableOn
    refine ⟨u,hu,?_⟩
    rw [df] at slope
    simpa only [z,velocity,Function.comp_apply,smul_eq_mul,← div_eq_inv_mul,
      M.knot_succ i,add_sub_cancel_left] using slope.symm
  let fixed := {i | M.knot i ≤ 1/4 ∨ 3/4 ≤ M.knot i}
  have pinned (i : ℕ) (_ : i ≤ n) (hi : i ∈ fixed) (hj : i+1 ∈ fixed) : z i ≠ z (i+1) := by
    intro eq
    obtain ⟨u,hu,d⟩ := vel i
    rw [velocity,eq,sub_self,smul_zero] at d
    change M.knot i ≤ 1/4 ∨ 3/4 ≤ M.knot i at hi
    change M.knot (i+1) ≤ 1/4 ∨ 3/4 ≤ M.knot (i+1) at hj
    rw [M.knot_succ] at hj hu
    rcases hi with h | h <;> rcases hj with h' | h' <;> linarith only [h,h',step,hu.1,hu.2,d]
  let tol := min ε ((1/2)/4*M.step^2)
  have htol : 0 < tol := lt_min hε (by positivity [M.step_pos])
  obtain ⟨w,fix,close,reg,sign⟩ := M.exists_regular_mesh_heights z n fixed pinned htol
  have last : M.knot (n+1) = 1 := unitMesh_last _
  have bound : M.knot n + M.step = 1 := (M.knot_succ n).symm.trans last
  obtain ⟨u,hu,v₀⟩ := vel 0
  obtain ⟨v,hv,vₙ⟩ := vel n
  rw [M.knot_succ,M.knot_zero,zero_add] at hu
  have down : M.velocity z 0 < 0 := by linarith only [v₀,hu.2,step]
  have up : 0 < M.velocity z n := by linarith only [vₙ,hv.1,bound,step]
  obtain ⟨x,hx,crit,positive,unique⟩ :=
    M.exists_unique_minimum_of_morse_window f smooth w (Nat.zero_le n) le_rfl (by norm_num : (0:ℝ)<1/2)
      (fun u _ ↦ by rw [formula,coreHeight_second_deriv]; norm_num)
      (fun i _ ↦ (close i).le.trans (min_le_right ..)) reg
      (neg_of_mul_pos_left (sign 0 (Nat.zero_le n) down.ne) down.le)
      (pos_of_mul_pos_left (sign n le_rfl up.ne') up.le)
  rw [M.knot_zero,zero_add,last] at hx
  refine ⟨w,fun i hi ↦ fix hi,fun i ↦ (close i).trans_le (min_le_left ..),reg,
    x,⟨M.radius_pos.trans_le hx.1,by linarith only [hx.2,M.radius_pos]⟩,positive,fun y ↦ ⟨fun dy ↦ ?_,
      fun eq ↦ eq ▸ crit⟩⟩
  obtain ⟨i,hi,hy,_⟩ := M.exists_window_of_critical w n reg dy
  apply unique y _ dy
  constructor
  · have nonneg : 0 ≤ M.knot i := mul_nonneg (Nat.cast_nonneg _) M.step_pos.le
    rw [M.knot_succ] at hy
    rw [M.knot_zero]
    linarith only [nonneg,hy.1,M.separated]
  · have mono : M.knot (i+1) ≤ M.knot n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ n by omega)) M.step_pos.le
    rw [M.knot_succ n]
    linarith only [mono,hy.2,M.separated]

end Turaev94.RibbonGraphs.QuadraticBend
