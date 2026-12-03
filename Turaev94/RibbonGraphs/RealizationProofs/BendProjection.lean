/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.BendSurface
public import Turaev94.RibbonGraphs.RealizationProofs.Planar

/-!
# Projected cores and critical points of quadratic bends

The core derivative has vertical component `f * (t - 1/2)`. Its only critical
parameter is a strict minimum for a cup and a strict maximum for a cap.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.QuadraticBend

open CategoryTheory Set Filter StandardProjection
open scoped Topology

noncomputable section

def coreHeight (f z t : ℝ) := z - f*(1/2)*depth t

theorem coreHeight_derivative (f z t : ℝ) : HasDerivAt (coreHeight f z) (f*(t-1/2)) t := by
  have h := ((hasDerivAt_depth t).const_mul (f*(1/2))).const_sub z
  convert h using 1
  · rfl
  · ring

theorem coreHeight_second_deriv (f z t : ℝ) : deriv (deriv (coreHeight f z)) t = f := by
  rw [funext fun v ↦ (coreHeight_derivative f z v).deriv]
  simpa only [id_eq, mul_one] using (((hasDerivAt_id t).sub_const (1/2)).const_mul f).deriv

theorem coreHeight_sub_half (f z t : ℝ) :
    coreHeight f z t - coreHeight f z (1/2) = f/2 * (t-1/2)^2 := by
  unfold coreHeight depth
  ring

theorem isLocalMin_coreHeight_iff {f z t : ℝ} (hf : f ≠ 0) :
    IsLocalMin (coreHeight f z) t ↔ 0 < f ∧ t = 1/2 := by
  constructor
  · intro h
    have hc := (coreHeight_derivative f z t).deriv.symm.trans h.deriv_eq_zero
    obtain rfl : t = 1/2 := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hf)
    refine ⟨?_, rfl⟩
    have hle : ∀ᶠ v in 𝓝[>] (1/2:ℝ), coreHeight f z (1/2) ≤ coreHeight f z v :=
      (show ∀ᶠ v in 𝓝 (1/2:ℝ), _ from h).filter_mono nhdsWithin_le_nhds
    obtain ⟨v,hv,he⟩ := (eventually_mem_nhdsWithin.and hle).exists
    rw [← sub_nonneg, coreHeight_sub_half] at he
    exact (by nlinarith only [nonneg_of_mul_nonneg_left he (sq_pos_of_pos (sub_pos.mpr hv))] : 0 ≤ f).lt_of_ne hf.symm
  · rintro ⟨pos,rfl⟩
    exact Eventually.of_forall fun v ↦ sub_nonneg.mp ((coreHeight_sub_half f z v).symm ▸
      mul_nonneg (by linarith : 0 ≤ f/2) (sq_nonneg _))

theorem isLocalMax_coreHeight_iff {f z t : ℝ} (hf : f ≠ 0) :
    IsLocalMax (coreHeight f z) t ↔ f < 0 ∧ t = 1/2 := by
  have he : coreHeight (-f) (-z) = -(coreHeight f z) := by
    funext x
    change -z - -f*(1/2)*depth x = -(z-f*(1/2)*depth x)
    ring
  constructor
  · intro h
    have h' : IsLocalMin (coreHeight (-f) (-z)) t := he ▸ h.neg
    exact ((isLocalMin_coreHeight_iff (neg_ne_zero.mpr hf)).mp h').imp neg_pos.mp id
  · rintro ⟨hn,ht⟩
    have h' := (isLocalMin_coreHeight_iff (z := -z) (neg_ne_zero.mpr hf)).mpr ⟨neg_pos.mpr hn,ht⟩
    rw [he] at h'
    simpa only [Pi.neg_apply, neg_neg] using h'.neg

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
variable {f z : ℝ} (chart : ∀ i, (G.surface.band i).param = point f z)

include chart

theorem projectedCore_eq (i : Fin G.surface.bands) (v : ℝ) :
    G.surface.projectedCore (.inl i) v = (3/2 + f*(1/2)*horizontal v, coreHeight f z v) := by
  change picture ((G.surface.band i).param (1/2,v)) = _
  rw [chart]
  norm_num [picture, point, Bend.radial, coreHeight]

theorem heightFunction_eq (i : Fin G.surface.bands) :
    G.surface.heightFunction (.inl i) = coreHeight f z :=
  funext fun v ↦ congrArg Prod.snd (projectedCore_eq chart i v)

theorem tangent_eq (i : Fin G.surface.bands) (v : {x : ℝ // x ∈ Icc 0 1}) :
    G.surface.tangent ⟨.inl i, v⟩ = (f*(1/2)*deriv horizontal v.val, f*(v.val-1/2)) := by
  change deriv (G.surface.projectedCore (.inl i)) v.val = _
  rw [funext (projectedCore_eq chart i)]
  exact ((((smooth_horizontal.differentiable (by decide) v.val).hasDerivAt.const_mul (f*(1/2))).const_add
    (3/2:ℝ)).prodMk (coreHeight_derivative f z v.val)).deriv

theorem tangent_ne_zero (hf : f ≠ 0) (ha : G.surface.annuli = 0) (p : G.surface.CorePoint) :
    G.surface.tangent p ≠ 0 := by
  obtain ⟨i | a, v⟩ := p
  · intro he
    rw [tangent_eq chart i v] at he
    have ht := (mul_eq_zero.mp (congrArg Prod.snd he)).resolve_left hf
    have hx := congrArg Prod.fst he
    change f*(1/2)*deriv horizontal v.val = 0 at hx
    rw [sub_eq_zero.mp ht, hasDerivAt_horizontal_half.deriv] at hx
    exact hf (by linarith)
  · exact Fin.elim0 (a.cast ha)

theorem zero_depth (ha : G.surface.annuli = 0) (hc : G.surface.coupons = 0)
    (p : Space) (hp : p ∈ G.surface.support) : p.2.1 = 0 := by
  rcases hp with (h|h)|h <;> obtain ⟨i, hi⟩ := mem_iUnion.mp h
  · obtain ⟨v,_,rfl⟩ := hi
    rw [chart]
    rfl
  · exact Fin.elim0 (i.cast ha)
  · exact Fin.elim0 (i.cast hc)

/-- Standard position of a planar tangle built from the bend chart. -/
def projection (hf : f ≠ 0) (ha : G.surface.annuli = 0) (hc : G.surface.coupons = 0) :
    StandardProjection G :=
  .ofPlanar (zero_depth chart ha hc) (fun q ↦ Fin.elim0 (q.cast hc))
    (fun q ↦ Fin.elim0 (q.cast hc)) (fun q ↦ Fin.elim0 (q.cast hc))
    (fun q ↦ Fin.elim0 (q.cast hc)) (fun i v hv ↦ by
      unfold pictureArea picture
      rw [chart i]
      simpa [orientedVolume] using jacobian_pos (f := f) (z := z) hf hv)
    (fun a ↦ Fin.elim0 (a.cast ha)) (fun q ↦ Fin.elim0 (q.cast hc)) (tangent_ne_zero chart hf ha)

end

end Turaev94.RibbonGraphs.QuadraticBend
