/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.FramingCrossings
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuation of crossings in a parallel diagram

An ordinary transverse overcrossing persists with its sign under a small radial
change of the underpassing curve. Along the diagonal, local coordinates from
the planar normal strip force the two angular parameters to agree.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Function Real Filter Topology
open scoped ContDiff

private abbrev Plane := ℝ × ℝ

/-- A planar derivative is invertible when its two column vectors are transverse. -/
theorem isInvertible_of_pictureArea_ne_zero {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {a b : ℝ × ℝ}
    (columns : ∀ v, L v = v.1 • a + v.2 • b) (h : pictureArea a b ≠ 0) :
    L.IsInvertible := by
  have ker : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hv' : L v = 0 := hv
    rw [columns] at hv'
    have hx : v.1*a.1 + v.2*b.1 = 0 := congrArg Prod.fst hv'
    have hy : v.1*a.2 + v.2*b.2 = 0 := congrArg Prod.snd hv'
    apply Prod.ext
    · apply (mul_eq_zero.mp (show v.1 * pictureArea a b = 0 from ?_)).resolve_right h
      unfold pictureArea
      linear_combination b.2 * hx - b.1 * hy
    · apply (mul_eq_zero.mp (show v.2 * pictureArea a b = 0 from ?_)).resolve_right h
      unfold pictureArea
      linear_combination a.1 * hy - a.2 * hx
  exact ⟨ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))),rfl⟩

/-- A smooth perturbation of the second projected branch carries a transverse
coincidence along a unique local branch in parameter space. -/
theorem exists_crossing_continuation (c : ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ × ℝ)
    (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) (u v : ℝ) (he : c u = g (0,v))
    (ha : pictureArea (deriv c u) (deriv (fun s ↦ g (0,s)) v) ≠ 0) :
    ∃ b : ℝ → ℝ × ℝ, Tendsto b (𝓝 0) (𝓝 (u,v)) ∧
      (∀ᶠ d in 𝓝 (0 : ℝ), c (b d).1 = g (d,(b d).2)) ∧
      ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (0,u,v), c p.2.1 = g (p.1,p.2.2) ↔ b p.1 = p.2 := by
  let F (p : ℝ × Plane) := c p.2.1 - g (p.1,p.2.2)
  let x : ℝ × Plane := (0,u,v)
  have smooth : ContDiff ℝ ∞ F :=
    (hc.comp contDiff_snd.fst).sub (hg.comp (contDiff_fst.prodMk contDiff_snd.snd))
  have dF := smooth.contDiffAt (x := x) |>.hasStrictFDerivAt_fderiv (by simp)
  let L := (fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have h₀ : ContDiff ℝ ∞ (fun t ↦ g (0,t)) := hg.comp (contDiff_const.prodMk contDiff_id)
  have inr (p : Plane) :
      HasFDerivAt (fun z : Plane ↦ ((0 : ℝ),z)) (ContinuousLinearMap.inr ℝ ℝ Plane) p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_id p)
  have dl : HasFDerivAt (fun z : Plane ↦ c z.1 - g (0,z.2)) L (u,v) :=
    dF.hasFDerivAt.comp (u,v) (inr (u,v))
  have dc := ((hc.differentiable (by simp) u).hasDerivAt.hasFDerivAt.comp (u,v)
    (hasFDerivAt_fst (𝕜 := ℝ))).sub
    (((h₀.differentiable (by simp) v).hasDerivAt.hasFDerivAt).comp (u,v) hasFDerivAt_snd)
  have inv : L.IsInvertible := by
    apply isInvertible_of_pictureArea_ne_zero (a := deriv c u) (b := -deriv (fun t ↦ g (0,t)) v)
    · intro w
      have h := DFunLike.congr_fun (dl.unique dc) w
      simpa [ContinuousLinearMap.comp_apply,sub_eq_add_neg] using h
    · intro h
      apply ha
      simp only [pictureArea,Prod.fst_neg,Prod.snd_neg,mul_neg] at h ⊢
      linarith
  refine ⟨_,dF.tendsto_implicitFunctionOfProdDomain inv,?_,?_⟩
  · simpa [F,x,he,sub_eq_zero] using dF.eventually_apply_implicitFunctionOfProdDomain inv
  · simpa [F,x,he,sub_eq_zero] using dF.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv

namespace LinkProjection

private noncomputable def normalChart {m : ℕ} (L : LinkProjection m) (i : Fin m) (p : ℝ × ℝ) : ℝ × ℝ :=
  let z := L.plane i p.1
  let v := deriv (L.plane i) p.1
  (z.re - p.2*v.im, z.im + p.2*v.re)

/-- Near a common parameter a crossing of the core and its twisted parallel
lies on the diagonal, even where the twist direction points along the viewing axis. -/
theorem eventually_eq_angle_of_pushOff_picture_eq {m : ℕ} (L : LinkProjection m) (i : Fin m)
    (k : ℤ) (θ : ℝ) :
    ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (0,θ,θ),
      picture (L.curve i p.2.1) = picture (L.pushOff i k p.1 p.2.2) → p.2.1 = p.2.2 := by
  let c := L.plane i
  have hc : ContDiff ℝ ∞ c := L.smooth_plane i
  have hv := (contDiff_infty_iff_deriv.mp hc).2
  let v := deriv c θ
  have dz := (hc.differentiable (by simp) θ).hasDerivAt
  have dre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ dz
  have dim := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ dz
  have dre' := (Complex.reCLM.contDiff.comp hv).differentiable (by simp) θ
  have dim' := (Complex.imCLM.contDiff.comp hv).differentiable (by simp) θ
  let p : Plane := (θ,0)
  have fst := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have snd := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := ((dre.hasFDerivAt.comp p fst).sub (snd.mul (dim'.hasFDerivAt.comp p fst))).prodMk
    ((dim.hasFDerivAt.comp p fst).add (snd.mul (dre'.hasFDerivAt.comp p fst)))
  have smooth : ContDiff ℝ ∞ (L.normalChart i) := by
    unfold normalChart
    change ContDiff ℝ ∞ (fun p : Plane ↦
      ((c p.1).re-p.2*(deriv c p.1).im,(c p.1).im+p.2*(deriv c p.1).re))
    exact (((Complex.reCLM.contDiff.comp hc).comp contDiff_fst).sub
      (contDiff_snd.mul ((Complex.imCLM.contDiff.comp hv).comp contDiff_fst))).prodMk
      (((Complex.imCLM.contDiff.comp hc).comp contDiff_fst).add
        (contDiff_snd.mul ((Complex.reCLM.contDiff.comp hv).comp contDiff_fst)))
  have inv : (fderiv ℝ (L.normalChart i) p).IsInvertible := by
    apply isInvertible_of_pictureArea_ne_zero (a := (v.re,v.im)) (b := (-v.im,v.re))
    · intro w
      rw [show fderiv ℝ (L.normalChart i) p = _ from h.fderiv]
      ext <;> simp [p,v,ContinuousLinearMap.comp_apply,smul_eq_mul] <;> ring
    · have pos := Complex.normSq_pos.mpr (L.regular i θ)
      change pictureArea (v.re,v.im) (-v.im,v.re) ≠ 0
      simpa [pictureArea,Complex.normSq_apply,sq] using pos.ne'
  obtain ⟨e,he⟩ := inv
  have dh := smooth.contDiffAt (x := p) |>.hasStrictFDerivAt_fderiv (by simp)
  rw [← he] at dh
  let U := dh.toOpenPartialHomeomorph (L.normalChart i)
  have mem : U.source ∈ 𝓝 p := U.open_source.mem_nhds dh.mem_toOpenPartialHomeomorph_source
  let base (x : ℝ × Plane) := (x.2.1,(0 : ℝ))
  let parallel (x : ℝ × Plane) := (x.2.2,x.1*cos (k*x.2.2))
  have hb : Tendsto base (𝓝 (0,θ,θ)) (𝓝 p) := (continuous_snd.fst.prodMk continuous_const).tendsto _
  have hc' : Continuous parallel := by unfold parallel; fun_prop
  have hyp : parallel (0,θ,θ) = p := by simp [parallel,p]
  have hp : Tendsto parallel (𝓝 (0,θ,θ)) (𝓝 p) := hyp ▸ hc'.tendsto _
  filter_upwards [hb mem,hp mem] with x hx hy eq
  apply congrArg Prod.fst (U.injOn hx hy ?_)
  change L.normalChart i (base x) = L.normalChart i (parallel x)
  change picture (L.curve i x.2.1) = picture (L.pushOff i k x.1 x.2.2) at eq
  apply Prod.ext
  · have h₁ := congrArg Prod.fst eq
    simp [normalChart,base,parallel,picture,pushOff,curve,ribbonDirection] at h₁ ⊢
    linarith
  · have h₂ := congrArg Prod.snd eq
    simp [normalChart,base,parallel,picture,pushOff,curve,ribbonDirection] at h₂ ⊢
    linarith

end LinkProjection
end Turaev94.KirbyCalculus
