/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Rescaling a through band between two cut heights

Both the parameter and the ambient height change affinely. The resulting
chart covers exactly the portion of the original band in the closed strip.
The differential carries the two marked tangent directions with a positive
factor in the height parameter.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

noncomputable section

/-- Ordered endpoints of a nonempty horizontal strip inside the slab. -/
structure HeightStrip where
  lower : ℝ
  upper : ℝ
  lower_nonneg : 0 ≤ lower
  lt : lower < upper
  upper_le_one : upper ≤ 1

namespace HeightStrip

variable (S : HeightStrip)

/-- Height in the original slab corresponding to a unit height. -/
def height (z : ℝ) := S.lower + (S.upper-S.lower)*z

/-- Unit height corresponding to a height in the strip. -/
def unitHeight (z : ℝ) := (z-S.lower)/(S.upper-S.lower)

theorem height_unitHeight (z : ℝ) : S.height (S.unitHeight z) = z := by
  unfold height unitHeight
  field_simp [sub_ne_zero.mpr S.lt.ne']
  ring

theorem unitHeight_height (z : ℝ) : S.unitHeight (S.height z) = z := by
  unfold height unitHeight
  field_simp [sub_ne_zero.mpr S.lt.ne']
  ring

theorem height_mem_iff {z : ℝ} : S.height z ∈ Icc S.lower S.upper ↔ z ∈ Icc 0 1 := by
  have pos := sub_pos.mpr S.lt
  change S.lower ≤ S.lower + _*z ∧ S.lower + _*z ≤ S.upper ↔ _
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨nonneg_of_mul_nonneg_right (by linarith only [lo] : 0 ≤ (S.upper-S.lower)*z) pos,
      (le_of_mul_le_mul_left (by linarith only [hi] : (S.upper-S.lower)*z ≤ (S.upper-S.lower)*1) pos)⟩
  · rintro ⟨lo,hi⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg pos.le lo),
      by linarith only [mul_le_mul_of_nonneg_left hi pos.le]⟩

theorem unitHeight_mem_iff {z : ℝ} :
    S.unitHeight z ∈ Icc 0 1 ↔ z ∈ Icc S.lower S.upper := by
  rw [← S.height_mem_iff, S.height_unitHeight]

theorem height_mem_unit {z : ℝ} (hz : z ∈ Icc 0 1) : S.height z ∈ Icc 0 1 :=
  Icc_subset_Icc S.lower_nonneg S.upper_le_one (S.height_mem_iff.mpr hz)

/-- Spatial point in the original strip at a point of the rescaled slab. -/
def embed (p : Space) : Space := (p.1,p.2.1,S.height p.2.2)

/-- The affine rescaling of the strip to unit ambient height. -/
def normalize (p : Space) : Space := (p.1,p.2.1,S.unitHeight p.2.2)

theorem embed_normalize (p : Space) : S.embed (S.normalize p) = p :=
  Prod.ext rfl (Prod.ext rfl (S.height_unitHeight _))

theorem normalize_embed (p : Space) : S.normalize (S.embed p) = p :=
  Prod.ext rfl (Prod.ext rfl (S.unitHeight_height _))

theorem smooth_embed : ContDiff ℝ ∞ S.embed := by unfold embed height; fun_prop
theorem smooth_normalize : ContDiff ℝ ∞ S.normalize := by unfold normalize unitHeight; fun_prop

def scaleLinear (r : ℝ) : Space →L[ℝ] Space :=
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz).prod (r • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz))

theorem scaleLinear_apply (r : ℝ) (p : Space) : scaleLinear r p = (p.1,p.2.1,r*p.2.2) := rfl

theorem hasFDerivAt_embed (p : Space) : HasFDerivAt S.embed (scaleLinear (S.upper-S.lower)) p := by
  convert (scaleLinear (S.upper-S.lower)).hasFDerivAt.const_add (0,0,S.lower) using 1
  ext q <;> simp [embed,height,scaleLinear_apply]

theorem hasFDerivAt_normalize (p : Space) :
    HasFDerivAt S.normalize (scaleLinear (S.upper-S.lower)⁻¹) p := by
  convert (scaleLinear (S.upper-S.lower)⁻¹).hasFDerivAt.const_add (0,0,-S.lower/(S.upper-S.lower))
    using 1
  ext q <;> simp [normalize,unitHeight,scaleLinear_apply]
  ring

theorem scaleLinear_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (scaleLinear r) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ eq
  simpa only [scaleLinear_apply,Prod.mk.injEq,mul_right_inj' hr] using eq

theorem scaleLinear_surjective {r : ℝ} (hr : r ≠ 0) : Function.Surjective (scaleLinear r) := by
  rintro ⟨x,y,z⟩
  exact ⟨(x,y,z/r),Prod.ext rfl (Prod.ext rfl (by change r * (z/r) = z; field_simp [hr]))⟩

private def paramLinear (r : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem hasFDerivAt_parameter (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1,S.height q.2)) (paramLinear (S.upper-S.lower)) p := by
  convert (paramLinear (S.upper-S.lower)).hasFDerivAt.const_add (0,S.lower) using 1
  ext <;> simp [paramLinear,height]

/-- The actual smooth band cut from a height-parametrized chart, with the same direction. -/
def band (B : Band) : Band where
  param p := S.normalize (B.param (p.1,S.height p.2))
  smooth := S.smooth_normalize.comp (B.smooth.comp (contDiff_fst.prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_snd))))
  immersion p hp := by
    have hd := (S.hasFDerivAt_normalize _).comp p
      (((B.smooth.differentiable (by decide) _).hasFDerivAt).comp p (S.hasFDerivAt_parameter p))
    change Function.Injective (fderiv ℝ (S.normalize ∘ B.param ∘ fun q ↦ (q.1,S.height q.2)) p)
    rw [hd.fderiv]
    apply (scaleLinear_injective (inv_ne_zero (sub_ne_zero.mpr S.lt.ne'))).comp
    apply (B.immersion (p.1,S.height p.2) ⟨hp.1,S.height_mem_unit hp.2⟩).comp
    rintro ⟨u,z⟩ ⟨w,t⟩ eq
    change (u,(S.upper-S.lower)*z) = (w,(S.upper-S.lower)*t) at eq
    obtain ⟨rfl, he⟩ := Prod.mk.inj eq
    exact Prod.ext rfl
      (mul_left_cancel₀ (sub_ne_zero.mpr S.lt.ne') he)
  embedding p hp q hq eq := by
    have e := B.embedding (show (p.1,S.height p.2) ∈ unitSquare from ⟨hp.1,S.height_mem_unit hp.2⟩)
      (show (q.1,S.height q.2) ∈ unitSquare from ⟨hq.1,S.height_mem_unit hq.2⟩)
      (Function.LeftInverse.injective S.embed_normalize eq)
    exact Prod.ext (show (p.1,S.height p.2).1 = (q.1,S.height q.2).1 from congrArg Prod.fst e)
      (Function.LeftInverse.injective S.unitHeight_height (congrArg Prod.snd e))
  start := B.start

/-- Membership in the rescaled band is membership in precisely the original height strip. -/
theorem mem_band_support (B : Band) (hB : ∀ p ∈ unitSquare, (B.param p).2.2 = p.2) (p : Space) :
    p ∈ (S.band B).support ↔ S.embed p ∈ B.support ∧ p.2.2 ∈ Icc 0 1 := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    have mem : (q.1,S.height q.2) ∈ unitSquare := ⟨hq.1,S.height_mem_unit hq.2⟩
    exact ⟨⟨_,mem,(S.embed_normalize _).symm⟩,by
      change S.unitHeight (B.param _).2.2 ∈ Icc 0 1
      rw [hB _ mem,S.unitHeight_height]
      exact hq.2⟩
  · rintro ⟨⟨q,hq,eq⟩,hz⟩
    have ht : q.2 = S.height p.2.2 := (hB q hq).symm.trans (congrArg (fun v : Space ↦ v.2.2) eq)
    exact ⟨(q.1,p.2.2),⟨hq.1,hz⟩,by
      change S.normalize (B.param (q.1,S.height p.2.2)) = p
      rw [← ht,Prod.mk.eta,eq,S.normalize_embed]⟩

/-- Transport of the two oriented surface tangents and an ambient vector to the unit slab. -/
theorem orientedVolume_band (B : Band) (p : ℝ × ℝ) (v : Space) :
    orientedVolume (fderiv ℝ (S.band B).param p (1,0)) (fderiv ℝ (S.band B).param p (0,1))
      (scaleLinear (S.upper-S.lower)⁻¹ v) =
    orientedVolume (fderiv ℝ B.param (p.1,S.height p.2) (1,0))
      (fderiv ℝ B.param (p.1,S.height p.2) (0,1)) v := by
  have hd := (S.hasFDerivAt_normalize _).comp p
    (((B.smooth.differentiable (by decide) _).hasFDerivAt).comp p (S.hasFDerivAt_parameter p))
  have diff : fderiv ℝ (S.band B).param p = _ := hd.fderiv
  rw [diff]
  have e₁ : paramLinear (S.upper-S.lower) (1,0) = (1,0) := Prod.ext rfl (mul_zero _)
  have e₂ : paramLinear (S.upper-S.lower) (0,1) = (S.upper-S.lower) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp [paramLinear]
  simp only [ContinuousLinearMap.comp_apply,e₁,e₂,map_smul,scaleLinear_apply,orientedVolume,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp [sub_ne_zero.mpr S.lt.ne']

end HeightStrip

end

end Turaev94.RibbonGraphs
