/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-!
# Smooth changes of slab height

The map on time and height has triangular differential. A positive height
derivative and surjectivity on each fiber therefore give a jointly smooth
inverse by the inverse function theorem. Fixing heights zero and one keeps
both boundary planes fixed throughout the motion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

private theorem smooth_fiber_inverse (h : ℝ × ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (pos : ∀ t z, 0 < deriv (fun w ↦ h (t,w)) z)
    (surj : ∀ t, Surjective fun z ↦ h (t,z)) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t z, g (t,h (t,z)) = z) ∧
      ∀ t z, h (t,g (t,z)) = z := by
  let F (p : ℝ × ℝ) := (p.1,h p)
  have mono (t : ℝ) := strictMono_of_deriv_pos (pos t)
  have bij : Bijective F := by
    constructor
    · rintro ⟨t,z⟩ ⟨t',w⟩ he
      obtain ⟨rfl,he⟩ := Prod.mk.inj he
      exact Prod.ext rfl ((mono t).injective he)
    · rintro ⟨t,w⟩
      obtain ⟨z,hz⟩ := surj t w
      exact ⟨(t,z),Prod.ext rfl hz⟩
  let E := Equiv.ofBijective F bij
  have smooth : ContDiff ℝ ∞ F := contDiff_fst.prodMk hh
  have deriv_fiber (t z : ℝ) : fderiv ℝ h (t,z) (0,1) = deriv (fun w ↦ h (t,w)) z := by
    exact ((hh.differentiable (by decide) (t,z)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z t).prodMk (hasDerivAt_id z))).deriv.symm
  have invSmooth : ContDiff ℝ ∞ E.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨p,rfl⟩ := bij.surjective y
    let D := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ h p)
    have inj : Injective D := by
      apply (injective_iff_map_eq_zero D).2
      rintro ⟨a,b⟩ he
      have h₀ : a = 0 := congrArg Prod.fst he
      subst a
      have h₁ : fderiv ℝ h p (0,b) = 0 := congrArg Prod.snd he
      rw [show ((0,b) : ℝ × ℝ) = b • (0,1) by simp, map_smul, deriv_fiber] at h₁
      exact Prod.ext rfl (eq_zero_of_ne_zero_of_mul_right_eq_zero (pos p.1 p.2).ne' h₁)
    let iso := (LinearEquiv.ofInjectiveEndo D.toLinearMap inj).toContinuousLinearEquiv
    have hd : HasFDerivAt F iso.toContinuousLinearMap p :=
      hasFDerivAt_fst.prodMk (hh.differentiable (by decide) p).hasFDerivAt
    have hc := smooth.contDiffAt.to_localInverse hd (by decide)
    apply hc.congr_of_eventuallyEq
    exact (smooth.contDiffAt.hasStrictFDerivAt hd (by decide)).localInverse_unique
      (Eventually.of_forall E.symm_apply_apply)
  have fst_inv (t z : ℝ) : (E.symm (t,z)).1 = t := congrArg Prod.fst (E.apply_symm_apply (t,z))
  refine ⟨fun p ↦ (E.symm p).2, invSmooth.snd, ?_, ?_⟩
  · intro t z
    exact congrArg Prod.snd (E.symm_apply_apply (t,z))
  · intro t z
    have he := congrArg Prod.snd (E.apply_symm_apply (t,z))
    change h (E.symm (t,z)) = z at he
    have hh : (t,(E.symm (t,z)).2) = E.symm (t,z) := Prod.ext (fst_inv t z).symm rfl
    exact (congrArg h hh).trans he

/-- A smoothly varying increasing change of height gives a relative ambient isotopy. -/
theorem exists_height_isotopy (h : ℝ × ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (pos : ∀ t z, 0 < deriv (fun w ↦ h (t,w)) z) (surj : ∀ t, Surjective fun z ↦ h (t,z))
    (start : ∀ z, h (0,z) = z) (bottom : ∀ t, h (t,0) = 0) (top : ∀ t, h (t,1) = 1) :
    ∃ I : AmbientIsotopy, ∀ t (p : Space), I.forward (t,p) = (p.1,p.2.1,h (t,p.2.2)) := by
  obtain ⟨g,hg,left,right⟩ := smooth_fiber_inverse h hh pos surj
  let lift (f : ℝ × ℝ → ℝ) (q : ℝ × Space) := (q.2.1, q.2.2.1, f (q.1,q.2.2.2))
  have sm (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lift f) :=
    contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk (hf.comp (contDiff_fst.prodMk contDiff_snd.snd.snd)))
  refine ⟨{
    forward := lift h, backward := lift g
    smooth := sm h hh, smooth_inv := sm g hg
    maps_slab := fun t _ p hp ↦ ?_
    inv_maps_slab := fun t _ p hp ↦ ?_
    left_inv := fun t _ p _ ↦ Prod.ext rfl (Prod.ext rfl (left t p.2.2))
    right_inv := fun t _ p _ ↦ Prod.ext rfl (Prod.ext rfl (right t p.2.2))
    start := fun p _ ↦ Prod.ext rfl (Prod.ext rfl (start p.2.2))
    fixed := fun t _ p hp ↦ ?_ }, fun _ _ ↦ rfl⟩
  · have mono := (strictMono_of_deriv_pos (pos t)).monotone
    exact ⟨(bottom t).symm.trans_le (mono hp.1), (mono hp.2).trans_eq (top t)⟩
  · have mono := strictMono_of_deriv_pos (pos t)
    change 0 ≤ g (t,p.2.2) ∧ g (t,p.2.2) ≤ 1
    exact ⟨mono.le_iff_le.mp (by simpa only [bottom, right] using hp.1),
      mono.le_iff_le.mp (by simpa only [top, right] using hp.2)⟩
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    change h (t,p.2.2) = p.2.2
    rcases hp with lo|hi
    · rw [lo, bottom]
    · rw [hi, top]

end Turaev94.RibbonGraphs
