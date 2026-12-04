/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
public import Turaev94.KirbyCalculus.InvarianceProofs.RadialMotion
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Ambient deformations of the boundary cores in a slide's pair of pants

A positive radial graph in the plane of the pants can replace a boundary
circle through an isotopy supported on any neighborhood of the swept annulus.
The angle at both ends is specified in radians.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.EmbeddedPants

open Set Function Real RibbonGraphs
open scoped ContDiff

variable (P : EmbeddedPants)

/-- Sweep a boundary circle to a smooth radial graph, staying on the given
embedded pants. The radial graph may be inside or outside the original circle. -/
theorem exists_isotopy_circle_to_radial (z : ℂ) (a : ℝ) (ha : 0 < a) (r : ℝ → ℝ)
    (smooth : ContDiff ℝ ∞ r) (period : Periodic r (2*π)) (pos : ∀ t, 0 < r t)
    (distinct : ∀ t, r t ≠ a)
    (inside : ∀ t (y : ℝ), y ∈ Icc 0 1 → circleMap z (a+y*(r t-a)) t ∈ pantsDomain)
    {U : Set Space} (op : IsOpen U)
    (track : ∀ t (y : ℝ), y ∈ Icc 0 1 → P.chart (circleMap z (a+y*(r t-a)) t) ∈ U) :
    ∃ J : SpaceIsotopy, (∀ v ∈ Icc (0 : ℝ) 1, ∀ p ∉ U, J.forward (v,p) = p) ∧
      ∀ t, J.forward (1,P.chart (circleMap z a t)) = P.chart (circleMap z (r t) t) := by
  let angle (p : ℝ × ℝ) := (2*π)*p.1
  let rad (p : ℝ × ℝ) := a+p.2*(r (angle p)-a)
  let ray (p : ℝ × ℝ) := circleMap 0 1 (angle p)
  let F (p : ℝ × ℝ) := z + (rad p : ℂ) * ray p
  have formula p : F p = circleMap z (rad p) (angle p) := by simp [F,ray,circleMap]
  have sr : ContDiff ℝ ∞ rad := contDiff_const.add (contDiff_snd.mul
    ((smooth.comp (contDiff_const.mul contDiff_fst)).sub contDiff_const))
  have sf : ContDiff ℝ ∞ F := contDiff_const.add ((Complex.ofRealCLM.contDiff.comp sr).mul
    ((contDiff_circleMap _ _).comp (contDiff_const.mul contDiff_fst)))
  have dr (p) (v : ℝ × ℝ) : fderiv ℝ rad p v =
      p.2 * (fderiv ℝ (r ∘ angle) p v) + (r (angle p)-a)*v.2 := by
    have dd := (smooth.comp (show ContDiff ℝ ∞ angle from contDiff_const.mul contDiff_fst)).differentiable (by decide) p
    have der := (hasFDerivAt_snd.mul (dd.hasFDerivAt.sub_const a)).const_add a
    exact DFunLike.congr_fun (show HasFDerivAt rad _ p from der).fderiv v
  have positive p (hy : p.2 ∈ Icc 0 1) : 0 < rad p := by
    by_cases h : p.2 = 1
    · simpa [rad,h] using pos (angle p)
    · have w : 0 < 1-p.2 := by linarith [lt_of_le_of_ne hy.2 h]
      dsimp only [rad]
      nlinarith [mul_pos w ha,mul_nonneg hy.1 (pos (angle p)).le]
  have unit (p) : ‖ray p‖ = 1 := by simp [ray]
  have nonzero p : ray p ≠ 0 := fun e ↦ by simpa [e] using unit p
  have derivF p (v : ℝ × ℝ) : fderiv ℝ F p v =
      ray p * ((fderiv ℝ rad p v : ℝ) + Complex.I * (rad p * (2*π) * v.1 : ℝ)) := by
    have da : HasFDerivAt angle ((2*π) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      change HasFDerivAt ((2*π) • (Prod.fst : ℝ × ℝ → ℝ)) _ p
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_smul (2*π)
    have dz := (hasDerivAt_circleMap 0 1 (angle p)).hasFDerivAt.comp p da
    have d := (((Complex.ofRealCLM.hasFDerivAt.comp p (sr.differentiable (by decide) p).hasFDerivAt).mul dz).const_add z)
    rw [(show HasFDerivAt F _ p from d).fderiv]
    change (rad p : ℂ) * (((2*π)*v.1 : ℝ) • (ray p * Complex.I)) +
      ray p * (fderiv ℝ rad p v : ℝ) = _
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring
  have regular p (hp : p ∈ unitSquare) : Injective (fderiv ℝ F p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    rw [derivF] at hv
    have zero := (mul_eq_zero.mp hv).resolve_left (nonzero p)
    have imag := congrArg Complex.im zero
    have real := congrArg Complex.re zero
    simp [Complex.mul_im,Complex.mul_re] at imag real
    have vx : v.1 = 0 := imag.resolve_left (positive p hp.2).ne'
    have derivAngle : fderiv ℝ (r ∘ angle) p v = 0 := by
      have der := (smooth.differentiable (by decide) (angle p)).hasFDerivAt.comp p
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2*π))
      rw [(show HasFDerivAt (r ∘ angle) _ p from der).fderiv]
      change fderiv ℝ r (angle p) ((2*π)*v.1) = 0
      simp only [vx,mul_zero,map_zero]
    rw [dr,derivAngle,mul_zero,zero_add] at real
    exact Prod.ext vx ((mul_eq_zero.mp real).resolve_left (sub_ne_zero.mpr (distinct _)))
  have inj : InjOn F (Ico 0 1 ×ˢ Icc 0 1) := by
    intro p hp q hq e
    have eq : (rad p : ℂ)*ray p = (rad q : ℂ)*ray q := add_left_cancel e
    have radii := congrArg norm eq
    simp only [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (positive p hp.2),abs_of_pos (positive q hq.2)] at radii
    rw [radii] at eq
    have rays := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (positive q hq.2).ne') eq
    have angles := injOn_circleMap_of_abs_sub_le' (c := (0:ℂ)) one_ne_zero (a := 0) (b := 2*π)
      (by simp) (x₁ := angle p) (x₂ := angle q)
      ⟨mul_nonneg two_pi_pos.le hp.1.1,by dsimp [angle]; nlinarith [mul_pos two_pi_pos (sub_pos.mpr hp.1.2)]⟩
      ⟨mul_nonneg two_pi_pos.le hq.1.1,by dsimp [angle]; nlinarith [mul_pos two_pi_pos (sub_pos.mpr hq.1.2)]⟩ rays
    have xs : p.1 = q.1 := mul_left_cancel₀ two_pi_pos.ne' angles
    dsimp only [rad] at radii
    rw [angles] at radii
    exact Prod.ext xs (mul_right_cancel₀ (sub_ne_zero.mpr (distinct _)) (add_left_cancel radii))
  let A : Annulus := {
    param := P.chart ∘ F
    smooth := P.smooth.comp sf
    immersion := fun p hp ↦ by
      rw [fderiv_comp p (P.smooth.differentiable (by decide) _) (sf.differentiable (by decide) _)]
      exact (P.regular _ (formula p ▸ inside (angle p) p.2 hp.2)).comp (regular p hp)
    embedding := fun _ hp _ hq eq ↦ inj hp hq (P.embedded
      ((formula _) ▸ inside _ _ hp.2) ((formula _) ▸ inside _ _ hq.2) eq)
    periodic := fun y _ x ↦ by
      change P.chart (F (x+1,y)) = P.chart (F (x,y))
      have shift : angle (x+1,y) = angle (x,y)+2*π := by dsimp [angle]; ring
      simp only [formula,rad,shift,period _,periodic_circleMap _ _ _]
    increasing := true }
  obtain ⟨J,fix,move⟩ := A.exists_isotopy_radial_levels ⟨0,le_rfl,zero_le_one⟩
    ⟨1,zero_le_one,le_rfl⟩ op (by
      rintro _ ⟨p,hp,rfl⟩
      change P.chart (F p) ∈ U
      rw [formula]
      exact track _ _ hp.2)
  refine ⟨J,fix,fun t ↦ ?_⟩
  have ht : angle (t/(2*π),0) = t := by dsimp only [angle]; field_simp
  have ht' : angle (t/(2*π),1) = t := ht
  have atEnds := move t
  change J.forward (1,P.chart (F (t/(2*π),0))) = P.chart (F (t/(2*π),1)) at atEnds
  simpa only [formula,rad,ht,ht',zero_mul,one_mul,add_zero,add_sub_cancel] using atEnds

end Turaev94.KirbyCalculus.EmbeddedPants
