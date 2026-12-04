/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding
public import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
public import Turaev94.RibbonGraphs.RealizationProofs.Orientation
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardTransport
import Mathlib.Tactic.LinearCombination

/-!
# Continuation of a transverse double point

In a smooth family of lifted curves, the two core parameters of a transverse
projected crossing are smooth functions of time locally. Every coincidence
sufficiently close in time and parameters belongs to this branch. The strict
depth order persists along the branch. Annular curves use their smooth periodic
extensions so that the local statement includes the angular seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology ContDiff

noncomputable section

private theorem invertible_of_area {P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {a b : ℝ × ℝ}
    (hp : ∀ v : ℝ × ℝ, P v = v.1 • a - v.2 • b) (hab : pictureArea a b ≠ 0) :
    P.IsInvertible := by
  have ker : P.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    rintro ⟨x,y⟩ hz
    change P (x,y) = 0 at hz
    rw [hp] at hz
    have hx : x * a.1 - y * b.1 = 0 := congrArg Prod.fst hz
    have hy : x * a.2 - y * b.2 = 0 := congrArg Prod.snd hz
    have left : x * pictureArea a b = 0 := by
      unfold pictureArea
      linear_combination b.2 * hx - b.1 * hy
    have right : y * pictureArea a b = 0 := by
      unfold pictureArea
      linear_combination a.2 * hx - a.1 * hy
    exact Prod.ext ((mul_eq_zero.mp left).resolve_right hab) ((mul_eq_zero.mp right).resolve_right hab)
  have onto : P.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))
  exact ⟨ContinuousLinearEquiv.ofBijective P ker onto, ContinuousLinearEquiv.coe_ofBijective ..⟩

/-- The moving lifted core, in time and the chart parameter. -/
def AmbientIsotopy.movingCore {k l : ℕ} (I : AmbientIsotopy) (G : RibbonSurface k l)
    (r : G.Strand) (x : ℝ × ℝ) : Space :=
  I.forward (x.1, G.coreCurve r x.2)

namespace AmbientIsotopy

variable {k l : ℕ} (I : AmbientIsotopy) (G : RibbonSurface k l)

theorem contDiff_movingCore (r : G.Strand) : ContDiff ℝ ∞ (I.movingCore G r) :=
  I.smooth.comp (contDiff_fst.prodMk ((G.contDiff_coreCurve r).comp contDiff_snd))

private theorem contDiff_picture : ContDiff ℝ ∞ picture :=
  contDiff_fst.prodMk contDiff_snd.snd

private theorem partial_difference (a b : ℝ × ℝ → ℝ × ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (τ : ℝ) (u : ℝ × ℝ)
    (v : ℝ × ℝ) :
    (fderiv ℝ (fun x : ℝ × (ℝ × ℝ) ↦ a (x.1,x.2.1) - b (x.1,x.2.2)) (τ,u) ∘L .inr ℝ ℝ (ℝ × ℝ)) v =
      v.1 • deriv (fun z ↦ a (τ,z)) u.1 - v.2 • deriv (fun z ↦ b (τ,z)) u.2 := by
  let F (x : ℝ × (ℝ × ℝ)) := a (x.1,x.2.1) - b (x.1,x.2.2)
  have da := ((ha.comp ((contDiff_const (c := τ)).prodMk contDiff_id)).differentiable (by decide) u.1).hasDerivAt
  have db := ((hb.comp ((contDiff_const (c := τ)).prodMk contDiff_id)).differentiable (by decide) u.2).hasDerivAt
  have hd := (da.hasFDerivAt.comp u hasFDerivAt_fst).sub
    (db.hasFDerivAt.comp u hasFDerivAt_snd)
  have hF : ContDiff ℝ ∞ F := (ha.comp (contDiff_fst.prodMk contDiff_snd.fst)).sub
    (hb.comp (contDiff_fst.prodMk contDiff_snd.snd))
  have chain := ((hF.differentiable (by decide) (τ,u)).hasFDerivAt).comp u
    (hasFDerivAt_prodMk_right τ u)
  exact DFunLike.congr_fun (chain.unique hd) v

/-- A transverse projected crossing continues uniquely in a product neighborhood
of its time and its two parameters, with its over/under order preserved. -/
theorem exists_crossing_branch (r s : G.Strand) (τ : ℝ) (u : ℝ × ℝ)
    (hp : picture (I.movingCore G r (τ,u.1)) = picture (I.movingCore G s (τ,u.2)))
    (depth : (I.movingCore G r (τ,u.1)).2.1 < (I.movingCore G s (τ,u.2)).2.1)
    (ht : pictureArea (deriv (fun z ↦ picture (I.movingCore G r (τ,z))) u.1)
      (deriv (fun z ↦ picture (I.movingCore G s (τ,z))) u.2) ≠ 0) :
    ∃ q : ℝ → ℝ × ℝ, q τ = u ∧ ContDiffAt ℝ ∞ q τ ∧
      (∀ᶠ t in 𝓝 τ, picture (I.movingCore G r (t,(q t).1)) = picture (I.movingCore G s (t,(q t).2)) ∧
        (I.movingCore G r (t,(q t).1)).2.1 < (I.movingCore G s (t,(q t).2)).2.1) ∧
      ∀ᶠ x : ℝ × (ℝ × ℝ) in 𝓝 (τ,u),
        picture (I.movingCore G r (x.1,x.2.1)) = picture (I.movingCore G s (x.1,x.2.2)) ↔ q x.1 = x.2 := by
  let a := picture ∘ I.movingCore G r
  let b := picture ∘ I.movingCore G s
  have ha := contDiff_picture.comp (I.contDiff_movingCore G r)
  have hb := contDiff_picture.comp (I.contDiff_movingCore G s)
  let F (x : ℝ × (ℝ × ℝ)) := a (x.1,x.2.1) - b (x.1,x.2.2)
  have hF : ContDiff ℝ ∞ F := (ha.comp (contDiff_fst.prodMk contDiff_snd.fst)).sub
    (hb.comp (contDiff_fst.prodMk contDiff_snd.snd))
  have hk := invertible_of_area (partial_difference a b ha hb τ u) ht
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let q := hF.contDiffAt.implicitFunction hn hk
  have hq : q τ = u := hF.contDiffAt.implicitFunction_apply_self hn hk
  have smooth : ContDiffAt ℝ ∞ q τ := hF.contDiffAt.contDiffAt_implicitFunction hn hk
  have zero : F (τ,u) = 0 := sub_eq_zero.mpr hp
  refine ⟨q,hq,smooth,?_,?_⟩
  · have lt : ∀ᶠ t in 𝓝 τ, (I.movingCore G r (t,(q t).1)).2.1 < (I.movingCore G s (t,(q t).2)).2.1 :=
      (((I.contDiff_movingCore G r).continuous.continuousAt.comp
        (continuousAt_id.prodMk smooth.continuousAt.fst)).snd.fst).eventually_lt
        (((I.contDiff_movingCore G s).continuous.continuousAt.comp
        (continuousAt_id.prodMk smooth.continuousAt.snd)).snd.fst) (by simpa only [Function.comp_apply,id_eq,hq] using depth)
    filter_upwards [hF.contDiffAt.eventually_apply_implicitFunction hn hk,lt] with t ht hlt
    exact ⟨sub_eq_zero.mp (ht.trans zero),hlt⟩
  · filter_upwards [hF.contDiffAt.eventually_apply_eq_iff_implicitFunction hn hk] with x hx
    change (a (x.1,x.2.1) = b (x.1,x.2.2)) ↔ q x.1 = x.2
    change (F x = F (τ,u) ↔ q x.1 = x.2) at hx
    simpa only [zero,F,sub_eq_zero] using hx

private theorem movingCore_zero (p : G.CorePoint) :
    I.movingCore G p.1 (0,p.2.val) = G.coreCurve p.1 p.2.val :=
  I.start _ (G.in_slab _ (G.core_mem_support p))

private theorem projected_deriv_zero (p : G.CorePoint) :
    deriv (fun z ↦ picture (I.movingCore G p.1 (0,z))) p.2.val = G.tangent p := by
  let c := G.coreCurve p.1
  let u := p.2.val
  have hs : c u ∈ slab := G.in_slab _ (G.core_mem_support p)
  have he : EqOn (I.timeMap 0) id slab := I.start
  have hd := fderivWithin_congr' (𝕜 := ℝ) he hs
  have hI := (I.contDiff_timeMap 0).differentiable (by decide) (c u)
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_slab _ hs) hI,
      fderivWithin_eq_fderiv (uniqueDiffOn_slab _ hs) differentiableAt_id, fderiv_id] at hd
  have dc := ((G.contDiff_coreCurve p.1).differentiable (by decide) u).hasDerivAt
  have moved := hI.hasFDerivAt.comp_hasDerivAt u dc
  rw [hd,ContinuousLinearMap.id_apply] at moved
  have pic := contDiff_picture.differentiable (by decide)
  have after := ((pic _).hasFDerivAt.comp_hasDerivAt u moved).deriv
  have before := ((pic _).hasFDerivAt.comp_hasDerivAt u dc).deriv
  change deriv (picture ∘ I.timeMap 0 ∘ c) u = deriv (picture ∘ c) u
  rw [after,before]
  change fderiv ℝ picture (I.movingCore G p.1 (0,p.2.val)) _ = _
  rw [I.movingCore_zero G p]

variable {C : Type*} [Category* C] [MonoidalCategory C]
  [RightRigidCategory C] {a b : List (SignedColor C)}

/-- Starting from any crossing of a standard projection, moving the two actual
cores along any given ambient isotopy gives this unique smooth local branch. -/
theorem exists_branch_of_overcrossing {H : ColoredRibbonSurface C a b} (D : StandardProjection H)
    {p q : H.surface.CorePoint} (h : H.surface.Overcrossing p q) :
    ∃ w : ℝ → ℝ × ℝ, w 0 = (p.2.val,q.2.val) ∧ ContDiffAt ℝ ∞ w 0 ∧
      (∀ᶠ t in 𝓝 0,
        picture (I.movingCore H.surface p.1 (t,(w t).1)) = picture (I.movingCore H.surface q.1 (t,(w t).2)) ∧
        (I.movingCore H.surface p.1 (t,(w t).1)).2.1 < (I.movingCore H.surface q.1 (t,(w t).2)).2.1) ∧
      ∀ᶠ x : ℝ × (ℝ × ℝ) in 𝓝 (0,(p.2.val,q.2.val)),
        picture (I.movingCore H.surface p.1 (x.1,x.2.1)) =
          picture (I.movingCore H.surface q.1 (x.1,x.2.2)) ↔ w x.1 = x.2 := by
  apply I.exists_crossing_branch H.surface p.1 q.1 0 (p.2.val,q.2.val)
  · simpa only [I.movingCore_zero H.surface p,I.movingCore_zero H.surface q] using! h.1
  · simpa only [I.movingCore_zero H.surface p,I.movingCore_zero H.surface q] using! h.2
  · simpa only [I.projected_deriv_zero H.surface p,I.projected_deriv_zero H.surface q] using!
      D.transverse p q h

end AmbientIsotopy

end

end Turaev94.RibbonGraphs
