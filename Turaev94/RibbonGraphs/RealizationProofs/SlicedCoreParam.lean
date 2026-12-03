/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedVertical
public import Turaev94.RibbonGraphs.CategoryProofs.ChainVelocity

/-!
# Reading compressed cores in a local strip parameter

A joined core may be parametrized in either direction relative to the old
core. Its height derivative acquires the signed speed of that parameter, and
at a critical point its second derivative acquires the square of the speed.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory StandardProjection
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t a b : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {K : ColoredRibbonSurface C a b}

/-- A longitudinal parameter on a constituent strip about a point of the
joined core. The one-sided interval accounts for a parameter on a strip end. -/
structure CoreCompression (G : ColoredRibbonSurface C s t) (K : ColoredRibbonSurface C a b)
    (plane : Base) (offset margin : ℝ) (p : G.surface.CorePoint) (q : K.surface.CorePoint) where
  parameter : ℝ → ℝ
  smooth : ContDiff ℝ ∞ parameter
  at_point : parameter q.2.val = p.2.val
  direction : 0 < (K.surface.direction q.1 * deriv parameter q.2.val) * G.surface.direction p.1
  color : StandardProjection.strandColor K q.1 = StandardProjection.strandColor G p.1
  interior : G.surface.InteriorParameter p → K.surface.InteriorParameter q
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  mem : q.2.val ∈ Icc lo hi
  height : (K.surface.heightFunction q.1) =ᶠ[𝓝[Icc lo hi] q.2.val]
    fun u ↦ offset + G.surface.heightFunction p.1 (parameter u) / 2
  spatial : margin < plane.atDistance (G.surface.location p).2 →
    K.surface.coreCurve q.1 =ᶠ[𝓝[Icc lo hi] q.2.val]
      fun u ↦ compressHeight offset (G.surface.coreCurve p.1 (parameter u))

namespace CoreCompression

variable {plane : Base} {offset margin : ℝ} {p : G.surface.CorePoint} {q : K.surface.CorePoint}
    (h : CoreCompression G K plane offset margin p q)

theorem speed_ne_zero : deriv h.parameter q.2.val ≠ 0 := by
  intro hz
  have hd := h.direction
  rw [hz,mul_zero,zero_mul] at hd
  exact hd.false

include h in
theorem level : (K.surface.location q).2 = offset + (G.surface.location p).2 / 2 := by
  change K.surface.heightFunction q.1 q.2.val = offset + G.surface.heightFunction p.1 p.2.val/2
  have he := h.height.eq_of_nhdsWithin h.mem
  simpa only [h.at_point] using he

include h in
theorem point_eq (hf : margin < plane.atDistance (G.surface.location p).2) :
    K.surface.coreCurve q.1 q.2.val = compressHeight offset (G.surface.coreCurve p.1 p.2.val) := by
  have he := (h.spatial hf).eq_of_nhdsWithin h.mem
  simpa only [h.at_point] using he

private theorem deriv_eq_of_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {x l u : ℝ} (hlu : l < u) (hx : x ∈ Icc l u)
    (he : f =ᶠ[𝓝[Icc l u] x] g) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv f x = deriv g x := by
  have uniq := uniqueDiffOn_Icc hlu x hx
  rw [← hf.hasDerivAt.hasDerivWithinAt.derivWithin uniq,← hg.hasDerivAt.hasDerivWithinAt.derivWithin uniq]
  exact he.derivWithin_eq_of_mem hx

theorem tangent_height : (K.surface.tangent q).2 =
    (G.surface.tangent p).2 * deriv h.parameter q.2.val / 2 := by
  let f := G.surface.heightFunction p.1
  have hf : ContDiff ℝ ∞ f := (G.surface.smooth_projectedCore p.1).snd
  have hd := ((((hf.differentiable (by decide) _).hasDerivAt.comp q.2.val
    ((h.smooth.differentiable (by decide) _).hasDerivAt)).div_const 2).const_add offset)
  rw [← K.surface.heightFunction_deriv_eq_tangent_snd,
    deriv_eq_of_germ h.lt h.mem h.height ((K.surface.smooth_projectedCore q.1).snd.differentiable (by decide) _)
      hd.differentiableAt]
  erw [hd.deriv,h.at_point]
  rw [← G.surface.heightFunction_deriv_eq_tangent_snd]

theorem tangent_width (hf : margin < plane.atDistance (G.surface.location p).2) :
    (K.surface.tangent q).1 = (G.surface.tangent p).1 * deriv h.parameter q.2.val := by
  let f (u : ℝ) := (G.surface.projectedCore p.1 u).1
  let k (u : ℝ) := (K.surface.projectedCore q.1 u).1
  have dh (S : RibbonSurface s.length t.length) (p : S.CorePoint) :
      deriv (fun u ↦ (S.projectedCore p.1 u).1) p.2.val = (S.tangent p).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val
      ((S.smooth_projectedCore p.1).differentiable (by decide) p.2.val).hasDerivAt).deriv
  have he : k =ᶠ[𝓝[Icc h.lo h.hi] q.2.val] f ∘ h.parameter :=
    (h.spatial hf).mono fun _ eq ↦ by
      have hx := congrArg (fun v : Space ↦ v.1) eq
      exact hx
  have d := (((G.surface.smooth_projectedCore p.1).fst.differentiable (by decide) _).hasDerivAt.comp
    q.2.val (h.smooth.differentiable (by decide) _).hasDerivAt)
  have hd := deriv_eq_of_germ h.lt h.mem he ((K.surface.smooth_projectedCore q.1).fst.differentiable
    (by decide) _) d.differentiableAt
  change deriv k q.2.val = _ at hd
  have hx := hd.trans d.deriv
  rw [h.at_point] at hx
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q.2.val
      ((K.surface.smooth_projectedCore q.1).differentiable (by decide) q.2.val).hasDerivAt).deriv).symm.trans
    (hx.trans (congrArg (· * _) (dh G.surface p)))

private theorem second_eq_of_germ {f g : ℝ → ℝ} {x l u : ℝ} (hlu : l < u) (hx : x ∈ Icc l u)
    (he : f =ᶠ[𝓝[Icc l u] x] g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    deriv (deriv f) x = deriv (deriv g) x := by
  have d : deriv f =ᶠ[𝓝[Icc l u] x] deriv g := by
    filter_upwards [eventually_eventually_nhdsWithin.2 he, self_mem_nhdsWithin] with y hy hym
    exact deriv_eq_of_germ hlu hym hy (hf.differentiable (by decide) _) (hg.differentiable (by decide) _)
  exact deriv_eq_of_germ hlu hx d ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by decide) _)
    ((contDiff_infty_iff_deriv.mp hg).2.differentiable (by decide) _)

theorem second_height (hz : (G.surface.tangent p).2 = 0) :
    deriv (deriv (K.surface.heightFunction q.1)) q.2.val =
      deriv (deriv (G.surface.heightFunction p.1)) p.2.val * (deriv h.parameter q.2.val)^2 / 2 := by
  let f := G.surface.heightFunction p.1
  have hf : ContDiff ℝ ∞ f := (G.surface.smooth_projectedCore p.1).snd
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hp' := (contDiff_infty_iff_deriv.mp h.smooth).2
  have hd (x : ℝ) := ((((hf.differentiable (by decide) _).hasDerivAt.comp x
    ((h.smooth.differentiable (by decide) _).hasDerivAt)).div_const 2).const_add offset).deriv
  have ds := (((hf'.differentiable (by decide) _).hasDerivAt.comp q.2.val
    (h.smooth.differentiable (by decide) _).hasDerivAt).mul
      (hp'.differentiable (by decide) _).hasDerivAt).div_const 2
  have z : deriv f p.2.val = 0 := (G.surface.heightFunction_deriv_eq_tangent_snd p).trans hz
  rw [second_eq_of_germ h.lt h.mem h.height (K.surface.smooth_projectedCore q.1).snd
    (contDiff_const.add ((hf.comp h.smooth).div_const 2))]
  erw [funext hd, ds.deriv]
  simp only [Function.comp_apply,h.at_point,z,zero_mul,add_zero]
  ring

end CoreCompression

end Turaev94.RibbonGraphs
