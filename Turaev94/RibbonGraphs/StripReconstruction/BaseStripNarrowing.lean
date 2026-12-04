/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.WidthContraction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.Hausdorff

/-!
# Uniform narrowing for a family of band charts

The compact subset consisting of the middle line and the two bases controls
a whole tapered strip. Including time as a coordinate gives one width and one
end margin for the entire motion and for all the bands simultaneously.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function Filter
open scoped Topology ContDiff

/-- The band core and both complete bases in material coordinates. -/
noncomputable def bandCoreAndBases : Set (ℝ × ℝ) :=
  {(1/2 : ℝ)} ×ˢ Icc 0 1 ∪ Icc 0 1 ×ˢ ({0,1} : Set ℝ)

theorem isCompact_bandCoreAndBases : IsCompact bandCoreAndBases :=
  (isCompact_singleton.prod isCompact_Icc).union (isCompact_Icc.prod (isCompact_singleton.insert _))

theorem bandCoreAndBases_subset_square : bandCoreAndBases ⊆ unitSquare := by
  rintro ⟨w,t⟩ (⟨hw,ht⟩ | ⟨hw,ht⟩)
  · exact ⟨(mem_singleton_iff.mp hw) ▸ (by norm_num : (1/2:ℝ) ∈ Icc 0 1),ht⟩
  · rcases ht with ht | ht
    · obtain rfl : t = 0 := ht
      exact ⟨hw,left_mem_Icc.mpr zero_le_one⟩
    · obtain rfl : t = 1 := ht
      exact ⟨hw,right_mem_Icc.mpr zero_le_one⟩

/-- A single width contraction carries the full parameter square into any open
neighborhood of the core and bases, uniformly over the unit time interval. -/
theorem exists_widthContraction_of_open {U : Set (ℝ × ℝ × ℝ)} (op : IsOpen U)
    (inside : Icc (0:ℝ) 1 ×ˢ bandCoreAndBases ⊆ U) :
    ∃ W : WidthContraction, ∀ a ∈ Icc (0:ℝ) 1, ∀ p ∈ unitSquare, (a,W.bandMap 1 p) ∈ U := by
  let gap (q : ℝ × ℝ × ℝ) := min |q.2.1-1/2| (min q.2.2 (1-q.2.2))
  have cont : Continuous gap := ((continuous_snd.fst.sub continuous_const).abs).min
    (continuous_snd.snd.min (continuous_const.sub continuous_snd.snd))
  let bad := (Icc (0:ℝ) 1 ×ˢ unitSquare) \ U
  have c : IsCompact bad := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).diff op
  have pos (q) (hq : q ∈ bad) : 0 < gap q := by
    obtain ⟨⟨ha,hw,ht⟩,out⟩ := hq
    have mid : q.2.1 ≠ 1/2 := fun eq ↦ out (inside ⟨ha,.inl ⟨eq,ht⟩⟩)
    have lo : q.2.2 ≠ 0 := fun eq ↦ out (inside ⟨ha,.inr ⟨hw,.inl eq⟩⟩)
    have hi : q.2.2 ≠ 1 := fun eq ↦ out (inside ⟨ha,.inr ⟨hw,.inr eq⟩⟩)
    exact lt_min (abs_pos.mpr (sub_ne_zero.mpr mid))
      (lt_min (lt_of_le_of_ne ht.1 lo.symm) (sub_pos.mpr (lt_of_le_of_ne ht.2 hi)))
  obtain ⟨ε,hε,lower⟩ := c.exists_forall_le' cont.continuousOn pos
  let W : WidthContraction := ⟨min ε 1,lt_min hε zero_lt_one,min_le_right ..,ε,hε⟩
  refine ⟨W,fun a ha p hp ↦ ?_⟩
  by_contra h
  have ge := lower (a,W.bandMap 1 p) ⟨⟨ha,W.bandMap_mem 1 hp⟩,h⟩
  have gm := ge.trans (min_le_left ..)
  have gt := ge.trans (min_le_right ..)
  have lo : ε ≤ p.2 := gt.trans (min_le_left ..)
  have hi : ε ≤ 1-p.2 := gt.trans (min_le_right ..)
  change ε ≤ |(W.bandMap 1 p).1 - 1/2| at gm
  rw [W.bandMap_one_middle lo (by change p.2 ≤ 1-ε; linarith),add_sub_cancel_left,
    abs_mul,abs_of_pos W.scale_pos] at gm
  have bound : |p.1-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
  have small := mul_le_mul_of_nonneg_left bound W.scale_pos.le
  have le : W.scale ≤ ε := min_le_left ..
  linarith only [gm,small,le,hε]

private theorem exists_injOn_of_injective_differential {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (sm : ContDiff ℝ ∞ f) {p : E} (inj : Injective (fderiv ℝ f p)) :
    ∃ U ∈ 𝓝 p, InjOn f U := by
  let L := fderiv ℝ f p
  obtain ⟨B,inv⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let A := B.toContinuousLinearMap
  have idL : A.comp L = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun u ↦ DFunLike.congr_fun inv u
  have s := A.contDiff.comp sm
  have h : HasFDerivAt (A ∘ f) (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap p := by
    change HasFDerivAt (A ∘ f) (ContinuousLinearMap.id ℝ E) p
    exact idL ▸ (A.hasFDerivAt.comp p (sm.differentiable (by decide) p).hasFDerivAt)
  let e := s.contDiffAt.toOpenPartialHomeomorph _ h (by decide)
  exact ⟨e.source,e.open_source.mem_nhds (s.contDiffAt.mem_toOpenPartialHomeomorph_source h _),
    fun _ hx _ hy eq ↦ e.injOn hx hy (congrArg A eq)⟩

private def track {E : Type*} (f : ℝ → (ℝ × ℝ) → E) (q : ℝ × ℝ × ℝ) := (q.1,f q.1 q.2)

private theorem track_injective_differential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → (ℝ × ℝ) → E}
    (sm : ContDiff ℝ ∞ (uncurry f)) (a : ℝ) (p : ℝ × ℝ)
    (inj : Injective (fderiv ℝ (f a) p)) : Injective (fderiv ℝ (track f) (a,p)) := by
  have hd := (sm.differentiable (by decide) (a,p)).hasFDerivAt
  have eq := (hasFDerivAt_fst.prodMk hd).fderiv
  have h := (hd.comp p (hasFDerivAt_prodMk_right a p)).fderiv
  apply (injective_iff_map_eq_zero _).2
  rintro ⟨b,u⟩ zero
  rw [show fderiv ℝ (track f) (a,p) = _ from eq] at zero
  obtain rfl : b = 0 := congrArg Prod.fst zero
  refine Prod.ext rfl (inj ?_)
  change fderiv ℝ (f a) p u = fderiv ℝ (f a) p 0
  rw [map_zero,show fderiv ℝ (f a) p = _ from h]
  exact congrArg Prod.snd zero

/-- An immersed motion that is embedded and pairwise disjoint on the core and
bases has embedded, pairwise disjoint tapered rectangles for its entire duration. -/
theorem exists_embedded_narrow_band_motion {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : ι → ℝ → (ℝ × ℝ) → E) (smooth : ∀ i, ContDiff ℝ ∞ (uncurry (P i)))
    (imm : ∀ i a, a ∈ Icc (0:ℝ) 1 → ∀ p ∈ bandCoreAndBases, Injective (fderiv ℝ (P i a) p))
    (emb : ∀ i a, a ∈ Icc (0:ℝ) 1 → InjOn (P i a) bandCoreAndBases)
    (apart : ∀ a ∈ Icc (0:ℝ) 1, Pairwise fun i j ↦
      Disjoint (P i a '' bandCoreAndBases) (P j a '' bandCoreAndBases)) :
    ∀ {region : Set (ℝ × ℝ × ℝ)}, IsOpen region → Icc (0:ℝ) 1 ×ˢ bandCoreAndBases ⊆ region →
    ∃ W : WidthContraction, ∀ a ∈ Icc (0:ℝ) 1,
      (∀ p ∈ unitSquare, (a,W.bandMap 1 p) ∈ region) ∧
      (∀ i p, p ∈ unitSquare → Injective (fderiv ℝ (P i a ∘ W.bandMap 1) p)) ∧
      (∀ i, InjOn (P i a ∘ W.bandMap 1) unitSquare) ∧
      Pairwise fun i j ↦ Disjoint ((P i a ∘ W.bandMap 1) '' unitSquare)
        ((P j a ∘ W.bandMap 1) '' unitSquare) := by
  intro region openRegion contains
  let K := Icc (0:ℝ) 1 ×ˢ bandCoreAndBases
  have compact : IsCompact K := isCompact_Icc.prod isCompact_bandCoreAndBases
  let F (i : ι) := track (P i)
  have sf (i) : ContDiff ℝ ∞ (F i) := contDiff_fst.prodMk (smooth i)
  have rank (i) (q : ℝ × ℝ × ℝ) (hq : q ∈ K) : Injective (fderiv ℝ (F i) q) :=
    track_injective_differential (smooth i) _ _ (imm i _ hq.1 _ hq.2)
  have inj (i) : InjOn (F i) K := by
    rintro ⟨a,p⟩ hp ⟨b,q⟩ hq eq
    obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
    exact Prod.ext rfl (emb i a hp.1 hp.2 hq.2 eq)
  choose U openU sub injU using fun i ↦ (inj i).exists_isOpen_superset compact
    (fun _ _ ↦ (sf i).continuous.continuousAt) fun p hp ↦
      exists_injOn_of_injective_differential (sf i) (rank i p hp)
  have disj : Pairwise fun i j ↦ Disjoint (𝓝ˢ (F i '' K)) (𝓝ˢ (F j '' K)) := by
    intro i j ne
    apply (SeparatedNhds.of_isCompact_isCompact (compact.image (sf i).continuous)
      (compact.image (sf j).continuous) _).disjoint_nhdsSet
    apply disjoint_left.mpr
    rintro _ ⟨⟨a,p⟩,hp,rfl⟩ ⟨⟨b,q⟩,hq,eq⟩
    obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
    exact disjoint_left.mp (apart b hq.1 ne) ⟨p,hp.2,rfl⟩ ⟨q,hq.2,eq⟩
  obtain ⟨V,hV,disjV⟩ := disj.exists_mem_filter_basis_of_disjoint fun i ↦ hasBasis_nhdsSet (F i '' K)
  let Z (i : ι) := {q | Injective (fderiv ℝ (F i) q)}
  have opZ (i) : IsOpen (Z i) :=
    ContinuousLinearMap.isOpen_injective.preimage ((sf i).continuous_fderiv (by decide))
  obtain ⟨W,inU⟩ := exists_widthContraction_of_open
    (openRegion.inter (isOpen_iInter_of_finite fun i ↦ ((openU i).inter (opZ i)).inter ((hV i).1.preimage (sf i).continuous)))
    (fun p hp ↦ ⟨contains hp,mem_iInter.mpr fun i ↦ ⟨⟨sub i hp,rank i p hp⟩,(hV i).2 (mem_image_of_mem _ hp)⟩⟩)
  have spos (v) := (W.factor_mem 1 (W.profile_mem v)).1
  have sw : ContDiff ℝ ∞ (W.bandMap 1) := W.smooth_bandMap.comp (contDiff_const.prodMk contDiff_id)
  have iw : Injective (W.bandMap 1) := (WidthContraction.affineWidth_leftInverse spos).injective
  have dw (p) : Injective (fderiv ℝ (W.bandMap 1) p) :=
    WidthContraction.affineWidth_immersion (by unfold WidthContraction.factor LateralPlacement.profile; fun_prop) spos p
  refine ⟨W,fun a ha ↦ ⟨fun p hp ↦ (inU a ha p hp).1,?_,?_,?_⟩⟩
  · intro i p hp
    let q := W.bandMap 1 p
    have ri := (mem_iInter.mp (inU a ha p hp).2 i).1.2
    have h := ((sf i).differentiable (by decide) (a,q)).hasFDerivAt.comp q (hasFDerivAt_prodMk_right a q)
    have spatial : ContDiff ℝ ∞ (P i a) := (smooth i).comp (contDiff_const.prodMk contDiff_id)
    have inj' : Injective (fderiv ℝ (P i a) q) := by
      intro u v eq
      have same := (hasFDerivAt_const a q).prodMk (spatial.differentiable (by decide) q).hasFDerivAt
      have eq' := same.unique h
      have d := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × E ↦ L u) eq'
      have e := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × E ↦ L v) eq'
      apply congrArg Prod.snd (ri (a₁ := (0,u)) (a₂ := (0,v)) _)
      exact d.symm.trans ((congrArg (Prod.mk (0:ℝ)) eq).trans e)
    rw [fderiv_comp _ (spatial.differentiable (by decide) _)
      (sw.differentiable (by decide) _)]
    exact inj'.comp (dw p)
  · intro i p hp q hq eq
    apply iw
    exact congrArg Prod.snd (injU i (mem_iInter.mp (inU a ha p hp).2 i).1.1
      (mem_iInter.mp (inU a ha q hq).2 i).1.1 (Prod.ext rfl eq))
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,eq⟩
    apply disjoint_left.mp (disjV ne) (mem_iInter.mp (inU a ha p hp).2 i).2
    exact (show F j (a,W.bandMap 1 q) = F i (a,W.bandMap 1 p) from Prod.ext rfl eq) ▸
      (mem_iInter.mp (inU a ha q hq).2 j).2

end Turaev94.RibbonGraphs
