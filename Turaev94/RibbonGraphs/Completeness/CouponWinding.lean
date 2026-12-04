/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponRotations
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.FinCases

/-!
# Integer turns of the horizontal coupon direction

In picture coordinates the horizontal unit vector is the complex number one.
After fixing the picture normal, its path is a loop in the unit circle.
Lifting its angle to the real line and interpolating there gives a homotopy
relative to the endpoints to an integral number of uniform full turns.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open scoped ContDiff RealInnerProductSpace
open Set Real

noncomputable section

/-- The uniform motion through `n` full turns in the oriented picture plane. -/
def fullTurnLoop (n : ℤ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp ((n * (2 * π)) * t.val)
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

private def turnAngle (n : ℤ) : C(unitInterval, ℝ) where
  toFun t := (n * (2 * π)) * t.val
  continuous_toFun := continuous_const.mul continuous_subtype_val

private theorem lift_fullTurnLoop (n : ℤ) :
    Circle.isCoveringMap_exp.liftPath (fullTurnLoop n).toContinuousMap 0
      ((fullTurnLoop n).source.trans Circle.exp_zero.symm) = turnAngle n := by
  apply ((Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr ?_).symm
  exact ⟨rfl, by simp [turnAngle]⟩

/-- The winding integer of an in-plane frame loop is unique even up to based homotopy. -/
theorem existsUnique_homotopic_fullTurnLoop (γ : Path (1 : Circle) 1) :
    ∃! n : ℤ, γ.Homotopic (fullTurnLoop n) := by
  let cov := Circle.isCoveringMap_exp
  let start := γ.source.trans Circle.exp_zero.symm
  let θ := cov.liftPath γ.toContinuousMap 0 start
  have expθ (t : unitInterval) : Circle.exp (θ t) = γ t := congrFun (cov.liftPath_lifts _ _ start) t
  have θ₀ : θ 0 = 0 := cov.liftPath_zero _ _ start
  obtain ⟨n, θ₁⟩ := Circle.exp_eq_one.mp ((expθ 1).trans γ.target)
  refine ⟨n, ⟨{
    toFun := fun q ↦ Circle.exp ((1 - q.1.val) * θ q.2 + q.1.val * turnAngle n q.2)
    continuous_toFun := Circle.exp.continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (θ.continuous.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
          ((turnAngle n).continuous.comp continuous_snd)))
    map_zero_left := fun t ↦ by simpa using expθ t
    map_one_left := fun t ↦ by simp [fullTurnLoop, turnAngle]
    prop' := ?_ }⟩, ?_⟩
  · intro s t ht
    obtain rfl | rfl := ht
    · simp [θ₀, turnAngle, γ.source]
    · simp only [turnAngle, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one, θ₁]
      rw [show (1 - (s : ℝ)) * (n * (2 * π)) + s * (n * (2 * π)) = n * (2 * π) by ring,
        Circle.exp_int_mul_two_pi]
      exact γ.target.symm
  · intro m hm
    have h := cov.liftPath_apply_one_eq_of_homotopicRel hm 0 start
      ((fullTurnLoop m).source.trans Circle.exp_zero.symm)
    change θ 1 = Circle.isCoveringMap_exp.liftPath _ _ _ 1 at h
    rw [lift_fullTurnLoop] at h
    have eq : (n : ℝ) * (2 * π) = m * (2 * π) := by simpa [θ₁, turnAngle] using h
    exact_mod_cast (mul_right_cancel₀ Real.two_pi_pos.ne' eq).symm

theorem norm_base_direction (R : FrameSpace ≃ₗᵢ[ℝ] FrameSpace) (h : R (coordinateAxis 1) = coordinateAxis 1) :
    ‖(⟨R (coordinateAxis 0) 0, R (coordinateAxis 0) 2⟩ : ℂ)‖ = 1 := by
  let v := R (coordinateAxis 0)
  have hy := R.inner_map_map (coordinateAxis 1) (coordinateAxis 0)
  rw [h] at hy
  have hv : v 1 = 0 := by simpa [EuclideanSpace.inner_single_left, v] using hy
  have hn := EuclideanSpace.real_norm_sq_eq v
  have normv : ‖v‖ = 1 := (R.norm_map _).trans (by simp)
  rw [normv, Fin.sum_univ_three, hv] at hn
  change ‖(⟨v 0, v 2⟩ : ℂ)‖ = 1
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
  change v 0 * v 0 + v 2 * v 2 = 1 ^ 2
  nlinarith only [hn]

/-- The horizontal base direction of a frame fixing the depth axis, in picture coordinates. -/
def basePhase (R : FrameSpace ≃ₗᵢ[ℝ] FrameSpace) (h : R (coordinateAxis 1) = coordinateAxis 1) : Circle :=
  ⟨⟨R (coordinateAxis 0) 0, R (coordinateAxis 0) 2⟩, mem_sphere_zero_iff_norm.mpr (norm_base_direction R h)⟩

theorem basePhase_one (h) : basePhase 1 h = 1 := by
  apply Subtype.ext
  apply Complex.ext <;> simp [basePhase]

/-- Read the horizontal direction throughout a planar frame loop. -/
def baseLoop (R : unitInterval → FrameSpace ≃ₗᵢ[ℝ] FrameSpace)
    (hR : ∀ v, Continuous (fun t ↦ R t v)) (h : ∀ t, R t (coordinateAxis 1) = coordinateAxis 1)
    (r₀ : R 0 = 1) (r₁ : R 1 = 1) : Path (1 : Circle) 1 where
  toFun t := basePhase (R t) (h t)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp (((EuclideanSpace.proj 0).continuous.comp (hR (coordinateAxis 0))).prodMk
      ((EuclideanSpace.proj 2).continuous.comp (hR (coordinateAxis 0))))
  source' := by simpa only [r₀] using basePhase_one (h := rfl)
  target' := by simpa only [r₁] using basePhase_one (h := rfl)

/-- Every smooth loop of rigid coupon frames admits a based deformation through rotations
to a planar frame loop. Its horizontal direction is based-homotopic to a unique integer
number of turns once that planar loop has been chosen. -/
theorem exists_planar_rotation_loop (R : ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace)
    (smooth : ∀ v, ContDiff ℝ ∞ (fun t ↦ R t v)) (r₀ : R 0 = 1) (r₁ : R 1 = 1)
    (orientation : ∀ t ∈ Icc (0 : ℝ) 1, (R t).det = 1) :
    ∃ (H : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace)
      (hc : ∀ v, ContDiffOn ℝ ∞ (fun x ↦ H x v) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (hn : ∀ t, H (1,t) (coordinateAxis 1) = coordinateAxis 1)
      (h₀ : ∀ s, H (s,0) = 1) (h₁ : ∀ s, H (s,1) = 1),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (H (s,t)).det = 1) ∧
      (∀ t, H (0,t) = R t) ∧
      ∃! n : ℤ, (baseLoop (fun t ↦ H (1,t.val)) (fun v ↦
        (hc v).continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
          (fun t ↦ ⟨⟨zero_le_one, le_rfl⟩, t.property⟩)) (fun t ↦ hn t.val) (h₀ 1) (h₁ 1)).Homotopic
          (fullTurnLoop n) := by
  obtain ⟨H, hc, hd, hR, he, hn⟩ := exists_rotation_homotopy_fixing_normal
    (coordinateAxis 1) (by simp) R smooth r₀ r₁ orientation
  exact ⟨H, hc, hn, fun s ↦ (he s).1, fun s ↦ (he s).2, hd, hR,
    existsUnique_homotopic_fullTurnLoop _⟩

end

end Turaev94.RibbonGraphs.CouponFrame
