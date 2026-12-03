/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainReparam
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Fiberwise changes of strip coordinates

An increasing regular reparametrization of one coordinate can vary smoothly
with the other. Acting on either the transverse or the longitudinal coordinate
keeps all four edges and the orientation of the parameter square.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

/-- A smooth family of oriented reparametrizations of the closed unit interval.
The first argument indexes the family and the second is the interval coordinate. -/
structure IntervalReparam where
  toFun : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  bijective : ∀ x ∈ Icc (0:ℝ) 1, BijOn (fun t ↦ toFun (x,t)) (Icc 0 1) (Icc 0 1)
  positive : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, 0 < deriv (fun z ↦ toFun (x,z)) t

namespace IntervalReparam

variable (g : IntervalReparam)

theorem strictMonoOn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    StrictMonoOn (fun t ↦ g.toFun (x,t)) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..)
    (g.smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht ↦ g.positive x hx t (interior_subset ht))

theorem at_zero (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : g.toFun (x,0) = 0 := by
  have zero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨t,ht,he⟩ := (g.bijective x hx).surjOn zero
  exact le_antisymm (((g.strictMonoOn x hx).monotoneOn zero ht ht.1).trans_eq he)
    ((g.bijective x hx).mapsTo zero).1

theorem at_one (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : g.toFun (x,1) = 1 := by
  have one : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨t,ht,he⟩ := (g.bijective x hx).surjOn one
  exact le_antisymm ((g.bijective x hx).mapsTo one).2
    (he.symm.trans_le ((g.strictMonoOn x hx).monotoneOn ht one ht.2))

private theorem eval_vertical (p : ℝ × ℝ) :
    fderiv ℝ g.toFun p (0,1) = deriv (fun t ↦ g.toFun (p.1,t)) p.2 :=
  ((g.smooth.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm

/-- Change the longitudinal coordinate, independently on each width fiber. -/
noncomputable def longitudinal : SquareReparam where
  toFun p := (p.1,g.toFun p)
  smooth := contDiff_fst.prodMk g.smooth
  bijective := by
    refine ⟨fun _ hp ↦ ⟨hp.1,(g.bijective _ hp.1).mapsTo hp.2⟩,?_,?_⟩
    · rintro ⟨x,t⟩ hx ⟨y,z⟩ hy he
      obtain ⟨rfl,he'⟩ := Prod.mk.inj he
      exact Prod.ext rfl ((g.bijective x hx.1).injOn hx.2 hy.2 he')
    · rintro ⟨x,t⟩ ht
      obtain ⟨z,hz,h⟩ := (g.bijective x ht.1).surjOn ht.2
      exact ⟨(x,z),⟨ht.1,hz⟩,Prod.ext rfl h⟩
  positive p hp := by
    have hd := hasFDerivAt_fst.prodMk (g.smooth.differentiable (by decide) p).hasFDerivAt
    rw [hd.fderiv]
    simpa [stripDet,g.eval_vertical] using g.positive p.1 hp.1 p.2 hp.2

/-- Change the transverse coordinate, independently on each longitudinal fiber. -/
noncomputable def transverse : SquareReparam where
  toFun p := (g.toFun (p.2,p.1),p.2)
  smooth := (g.smooth.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd
  bijective := by
    refine ⟨fun _ hp ↦ ⟨(g.bijective _ hp.2).mapsTo hp.1,hp.2⟩,?_,?_⟩
    · rintro ⟨u,t⟩ hp ⟨v,z⟩ hq he
      obtain ⟨h,rfl⟩ := Prod.mk.inj he
      exact Prod.ext ((g.bijective t hp.2).injOn hp.1 hq.1 h) rfl
    · rintro ⟨u,t⟩ hp
      obtain ⟨v,hv,h⟩ := (g.bijective t hp.2).surjOn hp.1
      exact ⟨(v,t),⟨hv,hp.2⟩,Prod.ext h rfl⟩
  positive p hp := by
    have swap := (hasFDerivAt_snd (p := p) (𝕜 := ℝ)).prodMk hasFDerivAt_fst
    have hd := (((g.smooth.differentiable (by decide) (p.2,p.1)).hasFDerivAt).comp p swap).prodMk
      hasFDerivAt_snd
    change 0 < stripDet (fderiv ℝ (fun q ↦ ((g.toFun ∘ fun z : ℝ × ℝ ↦ (z.2,z.1)) q,q.2)) p)
    rw [hd.fderiv]
    simpa [stripDet,g.eval_vertical] using g.positive p.2 hp.2 p.1 hp.1

end IntervalReparam

end Turaev94.RibbonGraphs
