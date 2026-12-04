/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation
import Turaev94.KirbyCalculus.InvarianceProofs.AnnularNeighborhood
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Embedded annuli along surgery components

In the oriented normal plane of a directed link component, use the left normal
of its regular planar shadow and the vector toward the viewer. Turning through
an integral number of rotations relative to these axes gives a periodic ribbon
direction. Compactness supplies pairwise disjoint embedded ribbons in the
complement of the old graph, with the prescribed cores in their original positions.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Function Topology CategoryTheory
open scoped ContDiff

namespace LinkProjection

variable {m : ℕ} (L : LinkProjection m) (i : Fin m)

theorem periodic_curve : Periodic (L.curve i) (2 * Real.pi) := by
  intro t
  simp only [curve, L.periodic_plane i t, L.periodic_depth i t]

theorem contDiff_curve : ContDiff ℝ ∞ (L.curve i) := by
  exact (Complex.reCLM.contDiff.comp (L.smooth_plane i)).prodMk
    ((L.smooth_depth i).neg.prodMk (Complex.imCLM.contDiff.comp (L.smooth_plane i)))

private theorem hasDerivAt_curve (t : ℝ) :
    HasDerivAt (L.curve i) ((deriv (L.plane i) t).re, -deriv (L.depth i) t,
      (deriv (L.plane i) t).im) t := by
  have h := ((L.smooth_plane i).differentiable (by decide) t).hasDerivAt
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).prodMk
    (((L.smooth_depth i).differentiable (by decide) t).hasDerivAt.neg.prodMk
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h))

/-- At angle zero the transverse direction is the left blackboard normal. The second
axis points toward the viewer, giving a positive frame with the directed tangent. -/
noncomputable def ribbonDirection (k : ℤ) (t : ℝ) : Space :=
  let v := deriv (L.plane i) t
  let a := (k : ℝ) * t
  (-v.im * Real.cos a, -Real.sin a, v.re * Real.cos a)

theorem periodic_ribbonDirection (k : ℤ) : Periodic (L.ribbonDirection i k) (2 * Real.pi) := by
  intro t
  have hd : deriv (L.plane i) (t + 2 * Real.pi) = deriv (L.plane i) t := by
    rw [← deriv_comp_add_const, funext (L.periodic_plane i)]
  simp only [ribbonDirection, hd, mul_add, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem contDiff_ribbonDirection (k : ℤ) : ContDiff ℝ ∞ (L.ribbonDirection i k) := by
  have ht := (contDiff_infty_iff_deriv.mp (L.smooth_plane i)).2
  have phase : ContDiff ℝ ∞ (fun t : ℝ ↦ (k : ℝ) * t) := contDiff_const.mul contDiff_id
  have cos := Real.contDiff_cos.comp phase
  exact ((Complex.imCLM.contDiff.comp ht).neg.mul cos).prodMk
    ((Real.contDiff_sin.comp phase).neg.prodMk ((Complex.reCLM.contDiff.comp ht).mul cos))

/-- The periodic strip, in turns longitudinally and signed transverse distance radially. -/
noncomputable def ribbonStrip (k : ℤ) (p : ℝ × ℝ) : Space :=
  let t := (2 * Real.pi) * p.1
  L.curve i t + p.2 • L.ribbonDirection i k t

theorem contDiff_ribbonStrip (k : ℤ) : ContDiff ℝ ∞ (L.ribbonStrip i k) := by
  have hθ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * Real.pi * p.1) := contDiff_const.mul contDiff_fst
  exact ((L.contDiff_curve i).comp hθ).add (contDiff_snd.smul ((L.contDiff_ribbonDirection i k).comp hθ))

theorem periodic_ribbonStrip (k : ℤ) (y : ℝ) : Periodic (fun t ↦ L.ribbonStrip i k (t,y)) 1 := by
  intro t
  simp only [ribbonStrip, mul_add, mul_one, L.periodic_curve i _, L.periodic_ribbonDirection i k _]

private theorem fderiv_ribbonStrip_core (k : ℤ) (t : ℝ) (v : ℝ × ℝ) :
    let θ := 2 * Real.pi * t
    let w := deriv (L.plane i) θ
    fderiv ℝ (L.ribbonStrip i k) (t,0) v =
      (2 * Real.pi * v.1) • (w.re, -deriv (L.depth i) θ, w.im) +
        v.2 • L.ribbonDirection i k θ := by
  let p := (t, (0 : ℝ))
  have ht := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_smul (2 * Real.pi)
  change HasFDerivAt (fun q : ℝ × ℝ ↦ 2 * Real.pi * q.1) _ p at ht
  have hc := (L.hasDerivAt_curve i (2 * Real.pi * p.1)).hasFDerivAt.comp p ht
  have hn := (((L.contDiff_ribbonDirection i k).differentiable (by decide) (2 * Real.pi * p.1)).hasFDerivAt).comp p ht
  have hd := hc.add (hasFDerivAt_snd.smul hn)
  change fderiv ℝ (L.ribbonStrip i k) p v = _
  rw [show fderiv ℝ (L.ribbonStrip i k) p = _ from hd.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, p, mul_assoc]

/-- The angular and radial derivatives are independent at every point of the core. -/
theorem injective_fderiv_ribbonStrip (k : ℤ) (t : ℝ) :
    Injective (fderiv ℝ (L.ribbonStrip i k) (t,0)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  rw [fderiv_ribbonStrip_core] at h
  let θ := 2 * Real.pi * t
  let v := deriv (L.plane i) θ
  let c := Real.cos ((k : ℝ) * θ)
  let s := Real.sin ((k : ℝ) * θ)
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun p : Space ↦ p.2.1) h
  have hz := congrArg (fun p : Space ↦ p.2.2) h
  change 2 * Real.pi * x * v.re + y * (-v.im * c) = 0 at hx
  change 2 * Real.pi * x * (-deriv (L.depth i) θ) + y * (-s) = 0 at hy
  change 2 * Real.pi * x * v.im + y * (v.re * c) = 0 at hz
  have hv : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    simpa only [Complex.normSq_apply, sq] using (Complex.normSq_pos.mpr (L.regular i θ)).ne'
  have hp : 2 * Real.pi * x * (v.re ^ 2 + v.im ^ 2) = 0 := by
    linear_combination v.re * hx + v.im * hz
  have hzero : x = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hv)).resolve_left
    (by positivity)
  subst x
  simp only [mul_zero, zero_mul, zero_add, mul_neg, neg_zero, neg_eq_zero] at hx hy hz
  have yz : y = 0 := by
    by_contra hn
    have hs : s = 0 := (mul_eq_zero.mp hy).resolve_left hn
    have hc : c ≠ 0 := by
      have hu := Real.sin_sq_add_cos_sq ((k : ℝ) * θ)
      change s ^ 2 + c ^ 2 = 1 at hu
      intro he
      norm_num [hs, he] at hu
    have h₁ := (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn)).resolve_right hc
    have h₂ := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)).resolve_right hc
    apply hv
    simp_all
  exact Prod.ext rfl yz

private noncomputable def projectedJacobian (f : ℝ × ℝ → Space) (p : ℝ × ℝ) : ℝ :=
  pictureArea (picture (fderiv ℝ f p (1,0))) (picture (fderiv ℝ f p (0,1)))

private theorem continuous_projectedJacobian {f : ℝ × ℝ → Space} (hf : ContDiff ℝ ∞ f) :
    Continuous (projectedJacobian f) := by
  have h := hf.continuous_fderiv (by simp)
  unfold projectedJacobian pictureArea picture
  fun_prop

private theorem projectedJacobian_ribbonStrip_zero (t : ℝ) :
    0 < projectedJacobian (L.ribbonStrip i 0) (t,0) := by
  let v := deriv (L.plane i) (2 * Real.pi * t)
  have hv := Complex.normSq_pos.mpr (L.regular i (2 * Real.pi * t))
  change 0 < Complex.normSq v at hv
  simp only [Complex.normSq_apply] at hv
  unfold projectedJacobian
  rw [fderiv_ribbonStrip_core, fderiv_ribbonStrip_core]
  simp only [ribbonDirection, Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one,
    mul_zero, zero_smul, add_zero, one_smul, zero_add, pictureArea, picture, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  change 0 < 2 * Real.pi * v.re * v.re - (2 * Real.pi * v.im) * (-v.im)
  nlinarith only [mul_pos (by positivity : 0 < 2 * Real.pi) hv]

end LinkProjection

namespace FramedLinkDiagram

variable {m : ℕ} (L : FramedLinkDiagram m)

/-- Thicken a specified component inside a specified neighborhood by a chosen integral
number of turns relative to the blackboard frame. -/
theorem exists_annulus (i : Fin m) (k : ℤ) (U : Set Space) (ho : IsOpen U)
    (hu : range (L.curve i) ⊆ U) :
    ∃ (A : Annulus) (ε : ℝ), 0 < ε ∧ A.increasing = true ∧ A.support ⊆ U ∧
      (∀ p, A.param p = L.ribbonStrip i k (p.1, ε * (p.2 - 1/2))) ∧
      (∀ θ, directedCircle A θ = L.curve i θ) ∧ (k = 0 → A.IsBlackboard) := by
  have hpos : 0 < 2 * Real.pi := by positivity
  have core : InjOn (fun t ↦ L.ribbonStrip i k (t,0)) (Ico 0 1) := by
    intro t ht s hs h
    have scaled (x : ℝ) (hx : x ∈ Ico 0 1) : 2 * Real.pi * x ∈ Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg hpos.le hx.1, mul_lt_of_lt_one_right hpos hx.2⟩
    let a : LinkParameter m := (i, ⟨_,scaled t ht⟩)
    let b : LinkParameter m := (i, ⟨_,scaled s hs⟩)
    have he : L.lifted a = L.lifted b := by
      change L.curve i (2 * Real.pi * t) = L.curve i (2 * Real.pi * s)
      simpa only [LinkProjection.ribbonStrip, zero_smul, add_zero] using h
    exact mul_left_cancel₀ hpos.ne' (congrArg (fun z : LinkParameter m ↦ z.2.val) (L.embedded he))
  let f := L.ribbonStrip i k
  let W := {p | k = 0 → 0 < LinkProjection.projectedJacobian f p}
  have hW : IsOpen W := by
    by_cases h : k = 0
    · simp only [W, h, forall_const]
      exact isOpen_lt continuous_const
        (LinkProjection.continuous_projectedJacobian (L.contDiff_ribbonStrip i k))
    · simp [W, h]
  obtain ⟨A,ε,hε,ha,hp,hU,hin⟩ := exists_annulus_of_periodic_strip _ (L.contDiff_ribbonStrip i k)
    (L.periodic_ribbonStrip i k) core (L.injective_fderiv_ribbonStrip i k) U ho
    (fun t ↦ by
      simp only [LinkProjection.ribbonStrip, zero_smul, add_zero]
      exact hu ⟨_,rfl⟩) W hW (fun t he ↦ by
        subst k
        exact L.projectedJacobian_ribbonStrip_zero i t)
  refine ⟨A,ε,hε,ha,hU,hp,?_,?_⟩
  · intro θ
    simp only [directedCircle, ha, ↓reduceIte, hp, sub_self, mul_zero, LinkProjection.ribbonStrip,
      zero_smul, add_zero]
    congr 1
    field_simp
  · intro hk p hmem
    let g (z : ℝ × ℝ) := (z.1, ε * (z.2 - 1/2))
    have hg : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub_const _ |>.const_smul ε)
    have hd : A.param = f ∘ g := funext hp
    rw [hd, fderiv_comp p ((L.contDiff_ribbonStrip i k).differentiable (by decide) _) hg.differentiableAt,
      hg.fderiv]
    have pos := hin p hmem hk
    change 0 < LinkProjection.projectedJacobian f (g p) at pos
    let d := fderiv ℝ f (g p)
    change 0 < pictureArea (picture (d (1, ε * 0))) (picture (d (0, ε * 1)))
    rw [mul_zero, mul_one, show ((0,ε) : ℝ × ℝ) = ε • (0,1) by simp, map_smul]
    change 0 < (d (1,0)).1 * (ε * (d (0,1)).2.2) - (d (1,0)).2.2 * (ε * (d (0,1)).1)
    change 0 < (d (1,0)).1 * (d (0,1)).2.2 - (d (1,0)).2.2 * (d (0,1)).1 at pos
    nlinarith only [mul_pos hε pos]

end FramedLinkDiagram

end Turaev94.KirbyCalculus
