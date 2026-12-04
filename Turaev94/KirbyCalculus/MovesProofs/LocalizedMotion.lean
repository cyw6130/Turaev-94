/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionTransport
import Turaev94.RibbonGraphs.CategoryLaws.IsotopyCutoff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Localizing spatial isotopies away from a Kirby circle

A short compactly supported displacement gives a diffeomorphism throughout
three-space. Subdividing time allows us to replace the ambient motion of a
surgery drawing on a compact set while fixing everything sufficiently far away.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.SpaceIsotopy

open RibbonGraphs Set Function Filter Metric
open scoped ContDiff NNReal Topology

private theorem bijective_add_displacement (f : Space → Space) (hf : LipschitzWith (1/2) f) :
    Bijective (fun x ↦ x + f x) := by
  constructor
  · intro x y h
    have eq : x-y = -(f x-f y) := by
      rw [eq_neg_iff_add_eq_zero]
      calc
        x-y+(f x-f y) = (x+f x)-(y+f y) := by abel
        _ = 0 := sub_eq_zero.mpr h
    have hnorm := congrArg norm eq
    rw [norm_neg] at hnorm
    have bound := lipschitzWith_iff_norm_sub_le.mp hf x y
    norm_num at bound
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
  · intro y
    let T (x : Space) := y - f x
    have lip : LipschitzWith (1/2) T := by
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro x z
      rw [show T x - T z = -(f x-f z) by dsimp [T]; abel, norm_neg]
      exact lipschitzWith_iff_norm_sub_le.mp hf x z
    have hT : ContractingWith (1/2) T := ⟨by norm_num,lip⟩
    let x := hT.fixedPoint T
    have hx : y - f x = x := hT.fixedPoint_isFixedPt
    exact ⟨x, (eq_sub_iff_add_eq.mp hx.symm)⟩

private theorem exists_small_motion (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (bound : ∀ x, ‖fderiv ℝ f x‖ ≤ 1/2) :
    ∃ I : SpaceIsotopy, (∀ x, I.forward (1,x) = x + f x) ∧
      ∀ t x, f x = 0 → I.forward (t,x) = x := by
  let g (t : ℝ) (x : Space) := (Real.smoothTransition t : ℝ) • f x
  have hg : ContDiff ℝ ∞ (uncurry g) := by dsimp [g,uncurry]; fun_prop
  have lip (t : ℝ) : LipschitzWith (1/2) (g t) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ((hf.const_smul _).differentiable (by decide))
    intro x
    rw [show fderiv ℝ (g t) x = Real.smoothTransition t • fderiv ℝ f x from
      ((hf.differentiable (by decide) x).hasFDerivAt.const_smul (Real.smoothTransition t : ℝ)).fderiv]
    change ‖_‖ ≤ ((1/2 : ℝ≥0) : ℝ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (bound x)
  let F (p : ℝ × Space) := (p.1,p.2 + g p.1 p.2)
  have smooth : ContDiff ℝ ∞ F := contDiff_fst.prodMk (contDiff_snd.add hg)
  have bij : Bijective F := by
    constructor
    · rintro ⟨t,x⟩ ⟨t',y⟩ h
      obtain ⟨rfl,he⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((bijective_add_displacement _ (lip t)).1 he)
    · rintro ⟨t,y⟩
      obtain ⟨x,hx⟩ := (bijective_add_displacement _ (lip t)).2 y
      exact ⟨(t,x),Prod.ext rfl hx⟩
  let E := Equiv.ofBijective F bij
  have inverse_smooth : ContDiff ℝ ∞ E.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨p,rfl⟩ := bij.surjective y
    let D := fderiv ℝ F p
    have hd := (smooth.differentiable (by decide) p).hasFDerivAt
    have inj : Injective D := by
      apply (injective_iff_map_eq_zero D).2
      rintro ⟨s,v⟩ he
      have dd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
        (hasFDerivAt_snd.add (hg.differentiable (by decide) p).hasFDerivAt)).fderiv
      change fderiv ℝ F p (s,v) = 0 at he
      rw [show fderiv ℝ F p = _ from dd] at he
      have hs : s = 0 := congrArg Prod.fst he
      subst s
      have hv : v + fderiv ℝ (uncurry g) p (0,v) = 0 := congrArg Prod.snd he
      have intro_fiber : HasFDerivAt (fun x : Space ↦ (p.1,x))
          ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have der := (((hg.differentiable (by decide) (p.1,p.2)).hasFDerivAt).comp p.2 intro_fiber).fderiv
      have fiber : fderiv ℝ (g p.1) p.2 v = fderiv ℝ (uncurry g) p (0,v) :=
        DFunLike.congr_fun der v
      rw [← fiber] at hv
      have hb := (fderiv ℝ (g p.1) p.2).le_opNorm v
      have hl := norm_fderiv_le_of_lipschitz (x₀ := p.2) ℝ (lip p.1)
      have hn := congrArg norm (eq_neg_of_add_eq_zero_left hv)
      rw [norm_neg] at hn
      norm_num at hl
      have hle := mul_le_mul_of_nonneg_right hl (norm_nonneg v)
      exact Prod.ext rfl (norm_eq_zero.mp (by linarith [norm_nonneg v]))
    let iso := (LinearEquiv.ofInjectiveEndo D.toLinearMap inj).toContinuousLinearEquiv
    have hiso : HasFDerivAt F iso.toContinuousLinearMap p := hd
    apply (smooth.contDiffAt.to_localInverse hiso (by decide)).congr_of_eventuallyEq
    exact (smooth.contDiffAt.hasStrictFDerivAt hiso (by decide)).localInverse_unique
      (Filter.Eventually.of_forall E.symm_apply_apply)
  have inv (t : ℝ) (p : Space) : F (t,(E.symm (t,p)).2) = (t,p) := by
    have h : (E.symm (t,p)).1 = t := congrArg Prod.fst (E.apply_symm_apply (t,p))
    have he : (t,(E.symm (t,p)).2) = E.symm (t,p) := Prod.ext h.symm rfl
    exact (congrArg F he).trans (E.apply_symm_apply (t,p))
  refine ⟨{ forward := fun p ↦ (F p).2, backward := fun p ↦ (E.symm p).2
            smooth := smooth.snd, smooth_inv := inverse_smooth.snd
            left_inv := fun t _ p ↦ congrArg Prod.snd (E.symm_apply_apply (t,p))
            right_inv := fun t _ p ↦ congrArg Prod.snd (inv t p)
            start := fun p ↦ by simp [F,g] }, (fun p ↦ ?_), fun t x h ↦ ?_⟩
  · change p + g 1 p = _
    simp [g]
  · change x + g t x = x
    simp [g,h]

/-- The cutoff displacement from time `s` to time `t`. Subtracting the two forward images
at the same inverse point makes a zero increment identically zero on ambient space. -/
private noncomputable def cutoffDisplacement (I : SpaceIsotopy) (ρ : Space → ℝ) (s t : ℝ) (x : Space) :
    Space := ρ x • (I.forward (t,I.backward (s,x)) - I.forward (s,I.backward (s,x)))

private theorem smooth_cutoffDisplacement (I : SpaceIsotopy) {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Space ↦ I.cutoffDisplacement ρ p.1.1 p.1.2 p.2) := by
  let back (p : (ℝ × ℝ) × Space) := I.backward (p.1.1,p.2)
  have hb : ContDiff ℝ ∞ back := I.smooth_inv.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (hρ.comp contDiff_snd).smul ((I.smooth.comp (contDiff_fst.snd.prodMk hb)).sub
    (I.smooth.comp (contDiff_fst.fst.prodMk hb)))

/-- A common time step controls the derivative on all of space, including outside the slab. -/
private theorem exists_cutoffDisplacement_bound (I : SpaceIsotopy) {ρ : Space → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist t s < δ →
      ∀ x, ‖fderiv ℝ (I.cutoffDisplacement ρ s t) x‖ ≤ 1/2 := by
  let D (p : (ℝ × ℝ) × Space) := I.cutoffDisplacement ρ p.1.1 p.1.2 p.2
  let A := (0 : Space →L[ℝ] (ℝ × ℝ)).prod (ContinuousLinearMap.id ℝ Space)
  let dD (p : (ℝ × ℝ) × Space) := (fderiv ℝ D p).comp A
  have hd := I.smooth_cutoffDisplacement hρ
  have he (s t : ℝ) (x : Space) : fderiv ℝ (I.cutoffDisplacement ρ s t) x = dD ((s,t),x) := by
    have ins : HasFDerivAt (fun y : Space ↦ ((s,t),y)) A x :=
      (hasFDerivAt_const (s,t) x).prodMk (hasFDerivAt_id x)
    exact ((hd.differentiable (by decide) ((s,t),x)).hasFDerivAt.comp x ins).fderiv
  have continuous : Continuous dD :=
    (hd.continuous_fderiv (by decide)).clm_comp continuous_const
  let time := Icc (0 : ℝ) 1
  have compact : IsCompact ((time ×ˢ time) ×ˢ tsupport ρ) := (isCompact_Icc.prod isCompact_Icc).prod hc
  obtain ⟨δ,hδ,control⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous continuous.continuousOn) (1/2) (by norm_num)
  refine ⟨δ,hδ,fun s hs t ht hst x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ρ
  · have hdist : dist ((s,t),x) ((s,s),x) < δ := by simpa [Prod.dist_eq] using hst
    have h := control ((s,t),x) (show ((s,t),x) ∈ (time ×ˢ time) ×ˢ tsupport ρ from ⟨⟨hs,ht⟩,hx⟩)
      ((s,s),x) (show ((s,s),x) ∈ (time ×ˢ time) ×ˢ tsupport ρ from ⟨⟨hs,hs⟩,hx⟩) hdist
    have diagonal : I.cutoffDisplacement ρ s s = fun _ ↦ 0 := by funext y; simp [cutoffDisplacement]
    rw [← he, ← he, diagonal, fderiv_const_apply, dist_zero_right] at h
    exact h.le
  · have eq : I.cutoffDisplacement ρ s t =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
      simp [cutoffDisplacement,hy]
    rw [eq.fderiv_eq, fderiv_const_apply, norm_zero]
    norm_num

/-- Localize an isotopy around its track on a compact set while fixing a closed
obstacle disjoint from the track. -/
theorem exists_compactly_supported_endpoint_avoiding (I : SpaceIsotopy) {K Z : Set Space}
    (hk : IsCompact K) (hz : IsClosed Z) (avoid : Disjoint (I.forward '' (Icc 0 1 ×ˢ K)) Z) :
    ∃ (J : SpaceIsotopy) (B : Set Space), IsCompact B ∧ Disjoint B Z ∧
      (∀ x ∈ K, J.forward (1,x) = I.forward (1,x)) ∧ ∀ t x, x ∉ B → J.forward (t,x) = x := by
  let track := I.forward '' (Icc 0 1 ×ˢ K)
  have ht : IsCompact track := (isCompact_Icc.prod hk).image I.smooth.continuous
  obtain ⟨ρ,hρ,hc,one,zero⟩ := exists_smooth_track_cutoff ht hz avoid
  obtain ⟨δ,hδ,small⟩ := I.exists_cutoffDisplacement_bound hρ hc
  let time := Icc (0 : ℝ) 1
  let A (t : ℝ) (x : Space) := I.forward (t,x)
  have next (s t : ℝ) (hs : s ∈ time) (ht' : t ∈ time) (near : dist t s < δ) :
      ∃ J : SpaceIsotopy, (∀ x ∈ K, J.forward (1,A s x) = A t x) ∧
        ∀ u x, x ∉ tsupport ρ → J.forward (u,x) = x := by
    let f := I.cutoffDisplacement ρ s t
    obtain ⟨J,move,fixed⟩ := exists_small_motion f
      ((I.smooth_cutoffDisplacement hρ).comp ((contDiff_const (c := (s,t))).prodMk contDiff_id)) (small s hs t ht' near)
    refine ⟨J,fun x hx ↦ ?_,fun u x hx ↦ ?_⟩
    · have h := (one (A s x) ⟨(s,x),⟨hs,hx⟩,rfl⟩).eq_of_nhds
      change ρ (A s x) = 1 at h
      rw [move]
      change A s x + ρ (A s x) • (A t (I.backward (s,I.forward (s,x))) -
        A s (I.backward (s,I.forward (s,x)))) = A t x
      rw [h,I.left_inv s hs,one_smul,add_sub_cancel]
    · apply fixed
      simp only [f,cutoffDisplacement,image_eq_zero_of_notMem_tsupport hx,zero_smul]
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have pos : (0 : ℝ) < N := (one_div_pos.mpr hδ).trans hN
  let atTime (n : ℕ) := (n : ℝ) / N
  have interval (n : ℕ) (hn : n ≤ N) : atTime n ∈ time :=
    ⟨div_nonneg (Nat.cast_nonneg n) pos.le,(div_le_one pos).mpr (by exact_mod_cast hn)⟩
  have step (n : ℕ) : dist (atTime (n+1)) (atTime n) < δ := by
    rw [Real.dist_eq,show atTime (n+1)-atTime n = 1/N by simp [atTime,add_div]]
    rw [abs_of_pos (one_div_pos.mpr pos),div_lt_iff₀ pos]
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hN
  have build (n : ℕ) (hn : n ≤ N) : ∃ J : SpaceIsotopy,
      (∀ x ∈ K, J.forward (1,x) = A (atTime n) x) ∧
      ∀ t x, x ∉ tsupport ρ → J.forward (t,x) = x := by
    induction n with
    | zero =>
      refine ⟨⟨Prod.snd,Prod.snd,contDiff_snd,contDiff_snd,fun _ _ _ ↦ rfl,
        fun _ _ _ ↦ rfl,fun _ ↦ rfl⟩,fun x _ ↦ ?_,fun _ _ _ ↦ rfl⟩
      change x = I.forward (atTime 0,x)
      rw [show atTime 0 = 0 by simp [atTime],I.start]
    | succ n ih =>
      obtain ⟨J,hJ,fJ⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨E,hE,fE⟩ := next _ _ (interval n (Nat.le_of_succ_le hn)) (interval _ hn) (step n)
      exact ⟨J.trans E,fun x hx ↦ (congrArg (fun p ↦ E.forward (1,p)) (hJ x hx)).trans (hE x hx),
        fun t x hx ↦ (congrArg (fun p ↦ E.forward (t,p)) (fJ t x hx)).trans (fE t x hx)⟩
  obtain ⟨J,hJ,fJ⟩ := build N le_rfl
  rw [show atTime N = 1 from div_self pos.ne'] at hJ
  exact ⟨J,tsupport ρ,hc,disjoint_right.mpr (fun _ hz ↦
    notMem_tsupport_iff_eventuallyEq.mpr (zero _ hz)),hJ,fJ⟩

/-- Replace a space isotopy on a compact set by one whose motion is the
identity outside a compact set, uniformly in time. -/
theorem exists_compactly_supported_endpoint (I : SpaceIsotopy) {K : Set Space} (hk : IsCompact K) :
    ∃ (J : SpaceIsotopy) (B : Set Space), IsCompact B ∧
      (∀ x ∈ K, J.forward (1,x) = I.forward (1,x)) ∧ ∀ t x, x ∉ B → J.forward (t,x) = x := by
  obtain ⟨J,B,hB,_,eq,fixed⟩ := I.exists_compactly_supported_endpoint_avoiding hk
    isClosed_empty (disjoint_empty _)
  exact ⟨J,B,hB,eq,fixed⟩

end Turaev94.KirbyCalculus.SpaceIsotopy
