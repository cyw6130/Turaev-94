/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rotations of a rigid coupon in Turaev I.4.9

A smooth loop of rotations of three-space deforms, relative to its ends, to
a loop fixing the picture normal. Choose a pole outside the moving normals.
Two reflections give a deformation through rotations, with the same formula
at every time, including when the normal returns to its initial value.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- Euclidean three-space carrying the rotations of a coupon frame. -/
abbrev FrameSpace := EuclideanSpace ℝ (Fin 3)

/-- The coordinate unit vectors in the ambient order `(x,y,z)`. -/
abbrev coordinateAxis (i : Fin 3) : FrameSpace := EuclideanSpace.single i 1

private theorem exists_missed_direction {n : ℝ → FrameSpace} (hn : Differentiable ℝ n) :
    ∃ p : FrameSpace, ‖p‖ = 1 ∧ ∀ t : ℝ, n t ≠ p := by
  let x₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let x₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let cone (x : FrameSpace) := x₁ x • n (x₀ x)
  let v : FrameSpace := EuclideanSpace.single 2 1
  have v₀ : x₀ v = 0 := by simp [x₀, v]
  have v₁ : x₁ v = 0 := by simp [x₁, v]
  have hv : v ≠ 0 := by
    intro h
    have := congrArg (fun x : FrameSpace ↦ x 2) h
    simp [v] at this
  have df (x : FrameSpace) := (x₁.hasFDerivAt.smul ((hn (x₀ x)).hasFDerivAt.comp x x₀.hasFDerivAt))
  have null : volume (cone '' (univ : Set FrameSpace)) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun x ↦ _)
      (fun x _ ↦ (df x).hasFDerivWithinAt)
    intro x _
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hk
    apply hv (LinearMap.ker_eq_bot.mp hk ?_)
    simp [v₀, v₁]
  have outside : ∃ q : FrameSpace, q ∉ range cone := by
    by_contra! he
    rw [image_univ, eq_univ_iff_forall.mpr he] at null
    exact (NeZero.ne (volume (univ : Set FrameSpace))) null
  obtain ⟨q, hq⟩ := outside
  have not_cone (t c : ℝ) : c • n t ≠ q := by
    intro h
    apply hq
    refine ⟨EuclideanSpace.single 0 t + EuclideanSpace.single 1 c, ?_⟩
    simpa [cone, x₀, x₁] using h
  have hq₀ : q ≠ 0 := by
    intro h
    exact not_cone 0 0 (by rw [zero_smul, h])
  refine ⟨‖q‖⁻¹ • q, by simp [norm_smul, hq₀], fun t he ↦ not_cone t ‖q‖ ?_⟩
  rw [he, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq₀), one_smul]

private def mirror (u : FrameSpace) : FrameSpace ≃ₗᵢ[ℝ] FrameSpace := (ℝ ∙ u)ᗮ.reflection

private theorem det_mirror {u : FrameSpace} (h : u ≠ 0) :
    (mirror u).det = -1 := by
  rw [mirror, Submodule.linearEquiv_det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton h, pow_one]

private theorem smooth_mirror {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u w : X → FrameSpace} {x : X}
    (hu : ContDiffAt ℝ ∞ u x) (hw : ContDiffAt ℝ ∞ w x) (hx : u x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z ↦ mirror (u z) (w z)) x := by
  simp only [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have coeff := (hu.inner ℝ hw).div (hu.norm_sq ℝ) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  exact (((coeff.smul hu).const_smul (2 : ℕ)).sub hw).neg

/-- Align a moving unit normal to its initial direction by rotations. At a time when
the normal already equals that direction the entire deformation is stationary. Both
the forward and inverse actions depend smoothly on the parameters and the vector. -/
theorem exists_normal_alignment (n : ℝ → FrameSpace) (smooth : ContDiff ℝ ∞ n) (unit : ∀ t, ‖n t‖ = 1) :
    ∃ A : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace,
      (∀ x : (ℝ × ℝ) × FrameSpace, x.1.1 ∈ Icc (0 : ℝ) 1 →
        ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ A y.1 y.2) x ∧
        ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ (A y.1).symm y.2) x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (A (s,t)).det = 1) ∧ (∀ t, A (0,t) = 1) ∧
      (∀ t, n t = n 0 → ∀ s, A (s,t) = 1) ∧ ∀ t, A (1,t) (n t) = n 0 := by
  obtain ⟨p, hp, miss⟩ := exists_missed_direction (smooth.differentiable (by decide))
  have nz (t s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s • n t - p ≠ 0 := by
    intro h
    have eq := sub_eq_zero.mp h
    have hs₁ := congrArg norm eq
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, unit, mul_one, hp] at hs₁
    exact miss t (by simpa only [hs₁, one_smul] using eq)
  let A (x : ℝ × ℝ) := (mirror (x.1 • n x.2 - p)).trans (mirror (x.1 • n 0 - p))
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have u₁ : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × FrameSpace ↦ z.1.1 • n z.1.2 - p) x :=
      (contDiffAt_fst.fst.smul (smooth.comp (contDiff_snd.comp contDiff_fst)).contDiffAt).sub
        contDiffAt_const
    have u₂ : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × FrameSpace ↦ z.1.1 • n 0 - p) x :=
      (contDiffAt_fst.fst.smul contDiffAt_const).sub contDiffAt_const
    have h₁ := nz x.1.2 x.1.1 hx
    have h₂ := nz 0 x.1.1 hx
    have v : ContDiffAt ℝ ∞ (Prod.snd : (ℝ × ℝ) × FrameSpace → FrameSpace) x := contDiffAt_snd
    have forward := smooth_mirror u₂ (smooth_mirror u₁ v h₁) h₂
    have backward := smooth_mirror u₁ (smooth_mirror u₂ v h₂) h₁
    exact ⟨forward, backward⟩
  · intro s hs t
    simp only [A, LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.det_trans,
      det_mirror (nz t s hs), det_mirror (nz 0 s hs), neg_mul_neg, one_mul]
  · intro t
    ext v
    simp [A, mirror]
  · intro t ht s
    ext v
    simp [A, ht, mirror]
  · intro t
    change mirror ((1 : ℝ) • n 0 - p) (mirror ((1 : ℝ) • n t - p) (n t)) = n 0
    simp only [one_smul, mirror, Submodule.reflection_sub ((unit t).trans hp.symm)]
    have h := Submodule.reflection_sub ((unit 0).trans hp.symm)
    calc
      _ = (ℝ ∙ (n 0 - p))ᗮ.reflection ((ℝ ∙ (n 0 - p))ᗮ.reflection (n 0)) := congrArg _ h.symm
      _ = n 0 := Submodule.reflection_reflection _ _

/-- A smooth loop of rigid frames based at the identity deforms through rotations
to a loop fixing the chosen unit normal. The two ends remain fixed throughout.
Smoothness is stated on each frame vector in the time and deformation parameters. -/
theorem exists_rotation_homotopy_fixing_normal
    (b : FrameSpace) (hb : ‖b‖ = 1)
    (R : ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace) (smooth : ∀ v, ContDiff ℝ ∞ (fun t ↦ R t v))
    (r₀ : R 0 = 1) (r₁ : R 1 = 1) (orientation : ∀ t ∈ Icc (0 : ℝ) 1, (R t).det = 1) :
    ∃ H : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace,
      (∀ v, ContDiffOn ℝ ∞ (fun x ↦ H x v) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (H (s,t)).det = 1) ∧
      (∀ t, H (0,t) = R t) ∧ (∀ s, H (s,0) = 1 ∧ H (s,1) = 1) ∧
      ∀ t, H (1,t) b = b := by
  obtain ⟨A, ha, hd, h₀, still, hn⟩ := exists_normal_alignment (fun t ↦ R t b) (smooth b)
    (fun t ↦ (R t).norm_map b |>.trans hb)
  refine ⟨fun x ↦ (R x.2).trans (A x), ?_, ?_, ?_, ?_, ?_⟩
  · intro v x hx
    have h := (ha (x, R x.2 v) hx.1).1
    exact (h.comp x (contDiffAt_id.prodMk ((smooth v).comp contDiff_snd).contDiffAt)).contDiffWithinAt
  · intro s hs t ht
    simp only [LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.det_trans, hd s hs t,
      orientation t ht, one_mul]
  · intro t
    change (R t).trans (A (0, t)) = _
    rw [h₀]
    exact LinearIsometryEquiv.trans_refl _
  · intro s
    have a₀ := still 0 rfl s
    have a₁ := still 1 (by rw [r₀, r₁]) s
    dsimp only
    rw [a₀, a₁, r₀, r₁]
    exact ⟨rfl, rfl⟩
  · intro t
    exact (hn t).trans (by rw [r₀]; rfl)

end

end Turaev94.RibbonGraphs.CouponFrame
