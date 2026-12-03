/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.PieceCollars
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Width orientation on a free band base

The chart determinant in the physical width-height plane is positive.
The height derivative points into the slab at the ends, so the base width
increases precisely when the chart and physical bases are of the same kind.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology

private theorem inward_deriv_nonneg {f : ℝ → ℝ} {v : ℝ} (df : HasDerivAt f v 0)
    (bounds : ∀ z ∈ Icc (0:ℝ) 1, f 0 ≤ f z) : 0 ≤ v := by
  have ext : IsMinOn f (Icc 0 1) 0 := bounds
  have tangent : (1:ℝ) ∈ posTangentConeAt (Icc (0:ℝ) 1) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add]
    exact (convex_Icc _ _).segment_subset ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  simpa using ext.isLocalMinOn.hasFDerivWithinAt_nonneg df.hasFDerivAt.hasFDerivWithinAt tangent

private theorem base_deriv_sign {f : ℝ → ℝ} {v : ℝ} (e d : Base) (df : HasDerivAt f v d.coordinate)
    (maps : MapsTo f (Icc 0 1) (Icc 0 1)) (atBase : f d.coordinate = e.coordinate) :
    (d = e → 0 ≤ v) ∧ (d ≠ e → v ≤ 0) := by
  have rev {t : ℝ} (ht : t ∈ Icc 0 1) : 1-t ∈ Icc 0 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have ds : HasDerivAt (fun t : ℝ ↦ 1-t) (-1) 0 := by simpa only [zero_sub,Pi.sub_def,id_eq] using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id 0)
  cases d <;> cases e <;> dsimp only [Base.coordinate] at df atBase
  · exact ⟨fun _ ↦ inward_deriv_nonneg df (fun t ht ↦ by rw [atBase]; exact (maps ht).1),fun h ↦ (h rfl).elim⟩
  · refine ⟨(fun h ↦ by cases h),fun _ ↦ ?_⟩
    have dv := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub df
    have nn := inward_deriv_nonneg dv (fun t ht ↦ by change 1-f 0 ≤ 1-f t; linarith [(maps ht).2])
    linarith
  · refine ⟨(fun h ↦ by cases h),fun _ ↦ ?_⟩
    have dg : HasDerivAt (fun t ↦ f (1-t)) (v*(-1)) 0 := (show HasDerivAt f v (1-0) by simpa using df).comp 0 ds
    have nn := inward_deriv_nonneg dg (fun t ht ↦ by simp only [sub_zero,atBase]; exact (maps (rev ht)).1)
    linarith
  · refine ⟨fun _ ↦ ?_,fun h ↦ (h rfl).elim⟩
    have dg : HasDerivAt (fun t ↦ f (1-t)) (v*(-1)) 0 := (show HasDerivAt f v (1-0) by simpa using df).comp 0 ds
    have nn := inward_deriv_nonneg ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub dg) (fun t ht ↦ by
      change 1-f (1-0) ≤ 1-f (1-t); rw [sub_zero,atBase]; linarith [(maps (rev ht)).2])
    linarith

/-- Monotonicity of the physical width along the parameter base of a free band. -/
theorem RibbonSurface.freeBase_width_order (G : RibbonSurface k l) (e : Base) (i : Fin (e.slots k l)) :
    let B := G.band (G.freeEnd e i).1
    let d := (G.freeEnd e i).2
    let f (x : ℝ) := (B.param (x,d.coordinate)).1
    (d = e → StrictMonoOn f (Icc 0 1)) ∧ (d ≠ e → StrictAntiOn f (Icc 0 1)) := by
  let B := G.band (G.freeEnd e i).1
  let d := (G.freeEnd e i).2
  let f (x : ℝ) := (B.param (x,d.coordinate)).1
  let g (z : ℝ) := (B.param (1/2,z)).2.2
  let p : ℝ × ℝ := (1/2,d.coordinate)
  let U := fderiv ℝ B.param p (1,0)
  let V := fderiv ℝ B.param p (0,1)
  have base (x : ℝ) (hx : x ∈ Icc 0 1) : B.param (x,d.coordinate) ∈ standardInterval i e.coordinate := by
    rw [← G.base_freeEnd e i]
    exact ⟨x,hx,rfl⟩
  have mid : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have pm : p ∈ unitSquare := ⟨mid,by dsimp [p]; cases d <;> norm_num [Base.coordinate]⟩
  have dx : HasDerivAt (fun x : ℝ ↦ (x,d.coordinate)) (1,0) (1/2) := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have dz : HasDerivAt (fun z : ℝ ↦ ((1/2:ℝ),z)) (0,1) d.coordinate := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have dp := (B.smooth.differentiable (by decide) p).hasFDerivAt
  have F : HasDerivAt f U.1 (1/2) := by
    have hh := dp.fst.comp_hasDerivAt_of_eq (1/2) dx rfl
    exact hh
  have heightU : HasDerivAt (fun x : ℝ ↦ (B.param (x,d.coordinate)).2.2) U.2.2 (1/2) := by
    have hh := dp.snd.snd.comp_hasDerivAt_of_eq (1/2) dx rfl
    exact hh
  have Uzero : U.2.2 = 0 := by
    have nb := Ioo_mem_nhds (a := (0:ℝ)) (b := (1:ℝ)) (show (0:ℝ) < 1/2 by norm_num) (by norm_num : (1/2:ℝ) < 1)
    have h : (fun x : ℝ ↦ (B.param (x,d.coordinate)).2.2) =ᶠ[𝓝 (1/2:ℝ)] (fun _ ↦ e.coordinate) :=
      Filter.Eventually.mono nb fun x hx ↦ (base x ⟨hx.1.le,hx.2.le⟩).2.2
    exact heightU.unique ((hasDerivAt_const _ e.coordinate).congr_of_eventuallyEq h)
  have H : HasDerivAt g V.2.2 d.coordinate := by
    have hh := dp.snd.snd.comp_hasDerivAt_of_eq d.coordinate dz rfl
    exact hh
  have signs := base_deriv_sign e d H (fun z hz ↦ G.in_slab _ (G.band_subset _ (mem_image_of_mem B.param
    (show (1/2,z) ∈ unitSquare from ⟨mid,hz⟩)))) (base _ mid).2.2
  obtain ⟨w,hw,orient⟩ := G.exists_band_orientation_collar e
  have atPlane := (base (1/2) mid).2.2
  have vol := (orient (G.freeEnd e i).1 (B.param p) (0,-1,0) (by
    rw [show (B.param p).2.2 = _ from atPlane,sub_self,abs_zero]; exact hw)).mpr
      ⟨mem_image_of_mem _ pm,by norm_num⟩
  obtain ⟨q,hq,he,vq⟩ := vol
  have qp := B.embedding hq pm he
  subst q
  have product : 0 < U.1 * V.2.2 := by
    change 0 < orientedVolume U V (0,-1,0) at vq
    simpa [orientedVolume,Uzero] using vq
  have cf : Continuous f := (B.smooth.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have inj : InjOn f (Icc 0 1) := by
    intro x hx y hy eq
    have he : B.param (x,d.coordinate) = B.param (y,d.coordinate) := Prod.ext eq (Prod.ext
      ((base x hx).2.1.trans (base y hy).2.1.symm) ((base x hx).2.2.trans (base y hy).2.2.symm))
    exact congrArg Prod.fst (B.embedding (x₁ := (x,d.coordinate)) (x₂ := (y,d.coordinate)) ⟨hx,pm.2⟩ ⟨hy,pm.2⟩ he)
  have derEq := F.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one _ mid)
  rcases cf.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one inj with inc|dec
  · refine ⟨fun _ ↦ inc,fun ne ↦ False.elim ?_⟩
    have sign := inc.monotoneOn.derivWithin_nonneg (x := (1/2:ℝ))
    rw [derEq] at sign
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos sign (signs.2 ne))) product
  · refine ⟨fun eq ↦ False.elim ?_,fun _ ↦ dec⟩
    have sign := dec.antitoneOn.derivWithin_nonpos (x := (1/2:ℝ))
    rw [derEq] at sign
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg sign (signs.1 eq))) product

end Turaev94.RibbonGraphs

