/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.DrawnSurface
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

namespace Turaev94.RibbonGraphs.HeightShift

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
private theorem exists_height_isotopy (h : ℝ × ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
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


noncomputable section

/-- Smooth transition from zero at the lower endpoint to one at the upper endpoint. -/
def rise (a b z : ℝ) := Real.smoothTransition ((z-a)/(b-a))

theorem smooth_rise (a b : ℝ) : ContDiff ℝ ∞ (rise a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem rise_zero {a b z : ℝ} (h : a < b) (hz : z ≤ a) : rise a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_pos.mpr h).le)

theorem rise_one {a b z : ℝ} (h : a < b) (hz : b ≤ z) : rise a b z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).mpr (by linarith))

private theorem rise_deriv_nonneg {a b : ℝ} (hab : a < b) (z : ℝ) : 0 ≤ deriv (rise a b) z :=
  (show Monotone (rise a b) from fun _ _ h ↦ Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h a) (sub_pos.mpr hab).le)).deriv_nonneg

/-- A nondecreasing smooth map equal to the constant `c` between the transition intervals
and equal to the identity beyond both intervals. -/
def plateau (a b c d e z : ℝ) :=
  z+(c-z)*rise a b z+(z-c)*rise d e z

private theorem smooth_plateau (a b c d e : ℝ) : ContDiff ℝ ∞ (plateau a b c d e) := by
  exact (contDiff_id.add ((contDiff_const.sub contDiff_id).mul (smooth_rise a b))).add
    ((contDiff_id.sub contDiff_const).mul (smooth_rise d e))

private theorem plateau_nonneg_deriv {a b c d e : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (z : ℝ) : 0 ≤ deriv (plateau a b c d e) z := by
  have hd₁ := ((smooth_rise a b).differentiable (by decide) z).hasDerivAt
  have hd₂ := ((smooth_rise d e).differentiable (by decide) z).hasDerivAt
  have hd := ((hasDerivAt_id z).add (((hasDerivAt_id z).const_sub c).mul hd₁)).add
    (((hasDerivAt_id z).sub_const c).mul hd₂)
  rw [show deriv (plateau a b c d e) z = _ from hd.deriv]
  dsimp only [id_eq]
  rcases le_or_gt z c with h|h
  · have hz : z < d := h.trans_lt hcd
    have hzero : rise d e =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds hz] with w hw using rise_zero hde hw.le
    rw [hzero.deriv_eq,deriv_const,rise_zero hde hz.le]
    nlinarith only [Real.smoothTransition.le_one ((z-a)/(b-a)),
      mul_nonneg (sub_nonneg.mpr h) (rise_deriv_nonneg hab z),show rise a b z = Real.smoothTransition ((z-a)/(b-a)) from rfl]
  · have hz : b < z := hbc.trans h
    have hone : rise a b =ᶠ[𝓝 z] fun _ ↦ 1 := by
      filter_upwards [lt_mem_nhds hz] with w hw using rise_one hab hw.le
    rw [hone.deriv_eq,deriv_const,rise_one hab hz.le]
    nlinarith only [show 0 ≤ rise d e z from Real.smoothTransition.nonneg _,
      mul_nonneg (sub_nonneg.mpr h.le) (rise_deriv_nonneg hde z)]

/-- Move a prescribed compact interior interval into a prescribed top collar. The
endpoint map is affine on the entire interval, so it preserves the midpoint of
each coupon's two base heights. Both boundary collars remain fixed pointwise. -/
theorem exists_affine_collar_isotopy {lo hi target : ℝ} (hl : 0 < lo) (ho : lo ≤ hi) (hh : hi < 1)
    (ht : target < 1) :
    ∃ (I : AmbientIsotopy) (ψ : ℝ → ℝ) (scale offset : ℝ), I.Collared ∧ ContDiff ℝ ∞ ψ ∧
      (∀ z, 0 < deriv ψ z) ∧ (∀ p : Space, I.endpoint p = (p.1,p.2.1,ψ p.2.2)) ∧
      (∀ t (p : Space), I.forward (t,p) = (p.1,p.2.1,(I.forward (t,(0,0,p.2.2))).2.2)) ∧
      0 < scale ∧ target < offset ∧ ∀ z ∈ Icc lo hi, ψ z = offset+scale*z := by
  let c := (1+max hi target)/2
  have h₁ : hi < c := by dsimp [c]; linarith [max_lt hh ht,le_max_left hi target]
  have h₂ : target < c := by dsimp [c]; linarith [le_max_right hi target,max_lt hh ht]
  have h₃ : c < 1 := by dsimp [c]; linarith [max_lt hh ht]
  have hc : 0 < c := hl.trans_le ho |>.trans h₁
  let d := (1+c)/2
  let e := (1+d)/2
  have hcd : c < d := by dsimp [d]; linarith
  have hde : d < e := by dsimp [e,d]; linarith
  have he : e < 1 := by dsimp [e,d]; linarith
  let b := lo/2
  let a := b/2
  have ha : 0 < a := by dsimp [a,b]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hb : b < lo := by dsimp [b]; linarith
  let f := plateau a b c d e
  have hbc := (hb.trans_le ho).trans h₁
  have H (z : ℝ) (hz : z ≤ a ∨ e ≤ z) : f z = z := by
    rcases hz with h|h
    · simp [f,plateau,rise_zero hab h,rise_zero hde (h.trans (hab.trans (hbc.trans hcd)).le)]
    · dsimp only [f,plateau]; rw [rise_one hde h,rise_one hab (by linarith)]; ring
  have hm (z : ℝ) (hz : z ∈ Icc lo hi) : f z = c := by
    simp [f,plateau,rise_one hab (hb.le.trans hz.1),rise_zero hde (hz.2.trans (h₁.trans hcd).le)]
  let ρ := min (1/2) ((c-target)/(2*c))
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos (sub_pos.mpr h₂) (by linarith))
  have hρ' : ρ < 1 := (min_le_left ..).trans_lt (by norm_num)
  have hoff : target < (1-ρ)*c := by
    have h := (le_div_iff₀ (by linarith : 0 < 2*c)).mp (min_le_right (1/2) ((c-target)/(2*c)))
    change ρ * (2*c) ≤ _ at h
    linarith
  let w (t : ℝ) := (1-ρ)*Real.smoothTransition t
  let h (p : ℝ × ℝ) := (1-w p.1)*p.2+w p.1*f p.2
  have sm : ContDiff ℝ ∞ h := by
    have hw : ContDiff ℝ ∞ w := contDiff_const.mul Real.smoothTransition.contDiff
    exact ((contDiff_const.sub (hw.comp contDiff_fst)).mul contDiff_snd).add
      ((hw.comp contDiff_fst).mul ((smooth_plateau ..).comp contDiff_snd))
  have fixed (t z : ℝ) (hz : z ≤ a ∨ e ≤ z) : h (t,z) = z := by dsimp only [h]; rw [H z hz]; ring
  have speed (t z : ℝ) : 0 < deriv (fun u ↦ h (t,u)) z := by
    have hd := ((hasDerivAt_id z).const_mul (1-w t)).add
      ((((smooth_plateau a b c d e).differentiable (by decide) z).hasDerivAt).const_mul (w t))
    rw [show deriv (fun u ↦ h (t,u)) z = _ from hd.deriv]
    have hw₀ : 0 ≤ w t := mul_nonneg (sub_nonneg.mpr hρ'.le) (Real.smoothTransition.nonneg _)
    have hw₁ : w t < 1 := by
      have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) (sub_nonneg.mpr hρ'.le)
      dsimp [w]; linarith
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hw₁) zero_lt_one)
      (mul_nonneg hw₀ (plateau_nonneg_deriv hab hbc hcd hde z))
  obtain ⟨I,hi'⟩ := exists_height_isotopy h sm speed
    (fun t z ↦ by
      have l := min_le_left z a
      have r := le_max_left z e
      obtain ⟨x,_,hx⟩ := intermediate_value_Icc (l.trans r) (sm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn
        (show z ∈ Icc (h (t,min z a)) (h (t,max z e)) by
          rw [fixed _ _ (.inl (min_le_right ..)),fixed _ _ (.inr (le_max_right ..))]
          exact ⟨l,r⟩)
      exact ⟨x,hx⟩)
    (fun z ↦ by simp [h,w,Real.smoothTransition.zero_of_nonpos le_rfl])
    (fun t ↦ fixed t 0 (.inl ha.le)) (fun t ↦ fixed t 1 (.inr he.le))
  refine ⟨I,fun z ↦ h (1,z),ρ,(1-ρ)*c,⟨min a (1-e),lt_min ha (sub_pos.mpr he),?_⟩,
    sm.comp (contDiff_const.prodMk contDiff_id),speed 1,hi' 1,(fun t p ↦ by rw [hi' t p,hi' t (0,0,p.2.2)]),hρ,hoff,?_⟩
  · intro p hp
    dsimp only [AmbientIsotopy.endpoint]
    rw [hi',fixed]
    rcases hp with h|h
    · exact .inl (h.le.trans (min_le_left ..))
    · exact .inr (by linarith [min_le_right a (1-e)])
  · intro z hp
    dsimp only [h,w]
    rw [Real.smoothTransition.one_of_one_le le_rfl,hm _ hp]
    ring

end

end Turaev94.RibbonGraphs.HeightShift
