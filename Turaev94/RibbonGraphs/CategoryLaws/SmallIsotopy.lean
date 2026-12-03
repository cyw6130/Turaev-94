/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Boundary-fixing isotopies from small smooth displacements

Straight-line interpolation of a displacement with derivative bounded by
one half gives diffeomorphisms. Contraction gives their global inverses,
and the inverse function theorem gives joint smoothness in space and time.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff NNReal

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

private theorem height_strictMono (f : Space → Space) (hf : LipschitzWith (1/2) f) (x y : ℝ) :
    StrictMono fun z ↦ z + (f (x,y,z)).2.2 := by
  intro a b hab
  let p : Space := (x,y,a)
  let q : Space := (x,y,b)
  have h := ((norm_snd_le (f p-f q).2).trans (norm_snd_le (f p-f q))).trans
    (lipschitzWith_iff_norm_sub_le.mp hf p q)
  have hn : ‖p-q‖ = b-a := by
    simp [p,q,Prod.norm_def,abs_of_neg (sub_neg.mpr hab), hab.le]
  rw [hn] at h
  change ‖(f p).2.2-(f q).2.2‖ ≤ _ at h
  rw [Real.norm_eq_abs] at h
  norm_num at h
  change a + (f p).2.2 < b + (f q).2.2
  linarith [le_abs_self ((f p).2.2-(f q).2.2)]

/-- A small displacement vanishing on the boundary is the endpoint of a smooth ambient isotopy. -/
theorem exists_ambientIsotopy_of_small_displacement (f : Space → Space) (hf : ContDiff ℝ ∞ f)
    (bound : ∀ x, ‖fderiv ℝ f x‖ ≤ 1/2) (fixed : ∀ p : Space, p.2.2 = 0 ∨ p.2.2 = 1 → f p = 0) :
    ∃ I : AmbientIsotopy, (∀ x, I.endpoint x = x + f x) ∧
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
  have boundary (t : ℝ) (p : Space) (h : p.2.2 = 0 ∨ p.2.2 = 1) : (F (t,p)).2 = p := by
    simp [F, g, fixed p h]
  have slab_iff (t : ℝ) (p : Space) : (F (t,p)).2 ∈ slab ↔ p ∈ slab := by
    rcases p with ⟨x,y,z⟩
    let h (s : ℝ) := s + (g t (x,y,s)).2.2
    have mono : StrictMono h := height_strictMono _ (lip t) x y
    have h0 : h 0 = 0 := congrArg (fun p : Space ↦ p.2.2) (boundary t (x,y,0) (.inl rfl))
    have h1 : h 1 = 1 := congrArg (fun p : Space ↦ p.2.2) (boundary t (x,y,1) (.inr rfl))
    change (0 ≤ h z ∧ h z ≤ 1) ↔ (0 ≤ z ∧ z ≤ 1)
    simpa only [h0, h1] using and_congr (mono.le_iff_le (a := 0) (b := z)) (mono.le_iff_le (a := z) (b := 1))
  have inv (t : ℝ) (p : Space) : F (t,(E.symm (t,p)).2) = (t,p) := by
    have h : (E.symm (t,p)).1 = t := congrArg Prod.fst (E.apply_symm_apply (t,p))
    have he : (t,(E.symm (t,p)).2) = E.symm (t,p) := Prod.ext h.symm rfl
    exact (congrArg F he).trans (E.apply_symm_apply (t,p))
  refine ⟨{ forward := fun p ↦ (F p).2, backward := fun p ↦ (E.symm p).2
            smooth := smooth.snd, smooth_inv := inverse_smooth.snd
            maps_slab := fun t _ p hp ↦ (slab_iff t p).mpr hp
            inv_maps_slab := fun t _ p hp ↦ (slab_iff t _).mp ((congrArg Prod.snd (inv t p)).symm ▸ hp)
            left_inv := fun t _ p _ ↦ congrArg Prod.snd (E.symm_apply_apply (t,p))
            right_inv := fun t _ p _ ↦ congrArg Prod.snd (inv t p)
            fixed := fun t _ p hp ↦ boundary t p hp
            start := fun p _ ↦ by simp [F,g] }, (fun p ↦ ?_), fun t x h ↦ ?_⟩
  · change p + g 1 p = _
    simp [g]
  · change x + g t x = x
    simp [g,h]

end Turaev94.RibbonGraphs

