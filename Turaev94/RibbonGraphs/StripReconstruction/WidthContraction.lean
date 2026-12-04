/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition
import Mathlib.Tactic.FunProp

/-!
# Smooth narrowing of band and annulus charts

A positive affine contraction in the transverse coordinate fixes the core.
On a band it tapers to the identity at each base. On an annulus it commutes
with angular translation, including across the seam. The chart changes
extend to smooth embeddings for every time of the motion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function LateralPlacement
open scoped ContDiff

noncomputable section

/-- Final fraction of ribbon width and the longitudinal margin for fixed band bases. -/
structure WidthContraction where
  scale : ℝ
  scale_pos : 0 < scale
  scale_le_one : scale ≤ 1
  endMargin : ℝ
  endMargin_pos : 0 < endMargin

namespace WidthContraction

variable (W : WidthContraction)

/-- Fraction of width retained for a given time and cutoff weight. -/
def factor (τ weight : ℝ) := 1 - Real.smoothTransition τ * weight * (1-W.scale)

theorem factor_mem (τ : ℝ) {w : ℝ} (hw : w ∈ Icc 0 1) :
    W.factor τ w ∈ Ioc 0 1 := by
  have h := mul_nonneg (Real.smoothTransition.nonneg τ) hw.1
  have le := (mul_le_of_le_one_left hw.1 (Real.smoothTransition.le_one τ)).trans hw.2
  have k := sub_nonneg.mpr W.scale_le_one
  exact ⟨by dsimp [factor]; linarith only [mul_le_of_le_one_left k le, W.scale_pos],
    sub_le_self _ (mul_nonneg h k)⟩

theorem profile_mem (z : ℝ) : profile W.endMargin z ∈ Icc 0 1 :=
  ⟨profile_nonneg .., (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

/-- Scale the first coordinate around its midpoint, keeping the second fixed. -/
def affineWidth (k : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1/2 + k p.2 * (p.1-1/2), p.2)

theorem affineWidth_leftInverse {k : ℝ → ℝ} (pos : ∀ v, 0 < k v) :
    LeftInverse (affineWidth (fun v ↦ (k v)⁻¹)) (affineWidth k) := by
  rintro ⟨u,v⟩
  refine Prod.ext ?_ rfl
  change 1/2 + (k v)⁻¹ * (1/2 + k v * (u-1/2) - 1/2) = u
  field_simp [(pos v).ne']
  ring

theorem affineWidth_immersion {k : ℝ → ℝ} (sk : ContDiff ℝ ∞ k) (pos : ∀ v, 0 < k v)
    (p : ℝ × ℝ) : Injective (fderiv ℝ (affineWidth k) p) := by
  let g := affineWidth (fun v ↦ (k v)⁻¹)
  have sf : ContDiff ℝ ∞ (affineWidth k) := by unfold affineWidth; fun_prop
  have sg : ContDiff ℝ ∞ g := by
    unfold g affineWidth
    exact (contDiff_const.add (((sk.inv (fun v ↦ (pos v).ne')).comp contDiff_snd).mul
      (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd
  have eq : g ∘ affineWidth k = id := funext (affineWidth_leftInverse pos)
  have hd := congrArg (fun f : (ℝ × ℝ) → (ℝ × ℝ) ↦ fderiv ℝ f p) eq
  rw [fderiv_comp _ (sg.differentiable (by decide) _) (sf.differentiable (by decide) _),
    fderiv_id] at hd
  intro a b h
  have h' := congrArg (fderiv ℝ g (affineWidth k p)) h
  change ((fderiv ℝ g (affineWidth k p)).comp (fderiv ℝ (affineWidth k) p)) a = _ at h'
  simpa only [← ContinuousLinearMap.comp_apply, hd, ContinuousLinearMap.id_apply] using h'

theorem width_mem {k u : ℝ} (hk : k ∈ Ioc 0 1) (hu : u ∈ Icc 0 1) :
    1/2 + k*(u-1/2) ∈ Icc (0:ℝ) 1 := by
  constructor
  · linarith only [mul_nonneg hk.1.le hu.1, hk.2]
  · linarith only [mul_le_of_le_one_right hk.1.le hu.2, hk.2]

/-- Width contraction tapering to the original parametrization on the two end collars. -/
def bandMap (τ : ℝ) := affineWidth (fun v ↦ W.factor τ (profile W.endMargin v))

/-- Width contraction independent of the angular coordinate of an annulus. -/
def annulusMap (τ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, 1/2 + W.factor τ 1 * (p.2-1/2))

theorem smooth_bandMap : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ W.bandMap p.1 p.2) := by
  unfold bandMap affineWidth factor profile
  fun_prop

theorem smooth_annulusMap : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ W.annulusMap p.1 p.2) := by
  unfold annulusMap factor
  fun_prop

theorem bandMap_mem (τ : ℝ) {p : ℝ × ℝ} (hp : p ∈ unitSquare) : W.bandMap τ p ∈ unitSquare :=
  ⟨width_mem (W.factor_mem τ (W.profile_mem p.2)) hp.1, hp.2⟩

theorem annulusMap_mem (τ : ℝ) {p : ℝ × ℝ} (hp : p ∈ unitSquare) : W.annulusMap τ p ∈ unitSquare :=
  ⟨hp.1, width_mem (W.factor_mem τ (right_mem_Icc.mpr zero_le_one)) hp.2⟩

theorem bandMap_zero (p : ℝ × ℝ) : W.bandMap 0 p = p := by
  simp [bandMap, affineWidth, factor]

theorem annulusMap_zero (p : ℝ × ℝ) : W.annulusMap 0 p = p := by
  simp [annulusMap, factor]

theorem bandMap_core (τ v : ℝ) : W.bandMap τ (1/2,v) = (1/2,v) := by
  simp [bandMap, affineWidth]

theorem annulusMap_core (τ v : ℝ) : W.annulusMap τ (v,1/2) = (v,1/2) := by
  simp [annulusMap]

theorem bandMap_end (τ : ℝ) (p : ℝ × ℝ)
    (hp : p.2 ≤ W.endMargin/2 ∨ 1-W.endMargin/2 ≤ p.2) : W.bandMap τ p = p := by
  have zero := hp.elim (profile_lower W.endMargin_pos) (profile_upper W.endMargin_pos)
  simp [bandMap, affineWidth, factor, zero]

/-- The embedded band at time `τ`, with its original direction. -/
def band (B : Band) (τ : ℝ) : Band where
  param := B.param ∘ W.bandMap τ
  smooth := B.smooth.comp (W.smooth_bandMap.comp (contDiff_const.prodMk contDiff_id))
  immersion p hp := by
    have pos := fun v ↦ (W.factor_mem τ (W.profile_mem v)).1
    have sm : ContDiff ℝ ∞ (fun v ↦ W.factor τ (profile W.endMargin v)) := by
      unfold factor profile
      fun_prop
    have sb : ContDiff ℝ ∞ (W.bandMap τ) :=
      W.smooth_bandMap.comp (contDiff_const.prodMk contDiff_id)
    rw [fderiv_comp _ (B.smooth.differentiable (by decide) _) (sb.differentiable (by decide) _)]
    exact (B.immersion _ (W.bandMap_mem τ hp)).comp (affineWidth_immersion sm pos p)
  embedding := (B.embedding.comp (affineWidth_leftInverse
    (fun v ↦ (W.factor_mem τ (W.profile_mem v)).1)).injective.injOn (fun _ ↦ W.bandMap_mem τ))
  start := B.start

/-- The embedded annulus at time `τ`, with the original periodic identification and direction. -/
def annulus (A : Annulus) (τ : ℝ) : Annulus where
  param := A.param ∘ W.annulusMap τ
  smooth := A.smooth.comp (W.smooth_annulusMap.comp (contDiff_const.prodMk contDiff_id))
  immersion p hp := by
    let k := W.factor τ 1
    have pos : 0 < k := (W.factor_mem τ (right_mem_Icc.mpr zero_le_one)).1
    let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (k • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hd : HasFDerivAt (W.annulusMap τ) L p :=
      hasFDerivAt_fst.prodMk (((hasFDerivAt_snd.sub_const (1/2)).const_mul k).const_add (1/2))
    rw [fderiv_comp _ (A.smooth.differentiable (by decide) _) hd.differentiableAt, hd.fderiv]
    apply (A.immersion _ (W.annulusMap_mem τ hp)).comp
    intro x y eq
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    exact Prod.ext hx (mul_left_cancel₀ pos.ne' hy)
  periodic u hu := A.periodic _ (width_mem (W.factor_mem τ (right_mem_Icc.mpr zero_le_one)) hu)
  embedding := by
    intro p hp q hq eq
    have mem {v : ℝ × ℝ} (hv : v ∈ Ico (0:ℝ) 1 ×ˢ Icc 0 1) :
        W.annulusMap τ v ∈ Ico (0:ℝ) 1 ×ˢ Icc 0 1 :=
      ⟨hv.1,width_mem (W.factor_mem τ (right_mem_Icc.mpr zero_le_one)) hv.2⟩
    have same := A.embedding (mem hp) (mem hq) eq
    have yy : 1/2 + W.factor τ 1 * (p.2-1/2) = 1/2 + W.factor τ 1 * (q.2-1/2) :=
      congrArg Prod.snd same
    have hx := congrArg Prod.fst same
    have hsub := mul_left_cancel₀ (W.factor_mem τ (right_mem_Icc.mpr zero_le_one)).1.ne'
      (add_left_cancel yy)
    exact Prod.ext hx (by linarith only [hsub])
  increasing := A.increasing

theorem bandMap_one_middle {p : ℝ × ℝ} (lo : W.endMargin ≤ p.2) (hi : p.2 ≤ 1-W.endMargin) :
    (W.bandMap 1 p).1 = 1/2 + W.scale*(p.1-1/2) := by
  simp only [bandMap, affineWidth, factor, profile_middle W.endMargin_pos lo hi,
    Real.smoothTransition.one_of_one_le le_rfl, one_mul, sub_sub_cancel]

theorem annulusMap_one (p : ℝ × ℝ) :
    (W.annulusMap 1 p).2 = 1/2 + W.scale*(p.2-1/2) := by
  simp only [annulusMap, factor, Real.smoothTransition.one_of_one_le le_rfl, one_mul,
    sub_sub_cancel]

end WidthContraction

end

end Turaev94.RibbonGraphs
