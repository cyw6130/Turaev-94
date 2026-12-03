/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardTransport
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Positive Jacobian of a smooth ambient isotopy of the slab

The spatial differential is invertible on the closed slab, including its boundary planes.
Its Jacobian varies continuously from one and never vanishes. Thus an ambient isotopy
preserves the signs of all oriented volumes, including those defining ribbon orientation.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

noncomputable section

/-- Jacobian determinant in the ambient ordered coordinates. -/
def spaceDet (L : Space →L[ℝ] Space) :=
  orientedVolume (L (1,0,0)) (L (0,1,0)) (L (0,0,1))

private def coordinateMatrix (p q r : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.1,p.2.1,p.2.2; q.1,q.2.1,q.2.2; r.1,r.2.1,r.2.2]

private theorem det_coordinateMatrix (p q r : Space) :
    (coordinateMatrix p q r).det = orientedVolume p q r := by
  rw [Matrix.det_fin_three]
  simp [coordinateMatrix,orientedVolume]
  ring

theorem orientedVolume_map (L : Space →L[ℝ] Space) (p q r : Space) :
    orientedVolume (L p) (L q) (L r) = spaceDet L * orientedVolume p q r := by
  have h (v : Space) : L v = v.1 • L (1,0,0) + v.2.1 • L (0,1,0) + v.2.2 • L (0,0,1) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    congr 1
    ext <;> simp
  let M := coordinateMatrix (L (1,0,0)) (L (0,1,0)) (L (0,0,1))
  have hm : coordinateMatrix (L p) (L q) (L r) = coordinateMatrix p q r * M := by
    rw [h p,h q,h r]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,coordinateMatrix,Matrix.mul_apply,Fin.sum_univ_three]
  rw [← det_coordinateMatrix,hm,Matrix.det_mul,det_coordinateMatrix,mul_comm]
  exact congrArg (· * orientedVolume p q r) (det_coordinateMatrix ..)

private theorem fderiv_eq_id {F : Space → Space} (h : EqOn F id slab)
    (hd : Differentiable ℝ F) {p : Space} (hp : p ∈ slab) : fderiv ℝ F p = ContinuousLinearMap.id ℝ Space := by
  have h' := fderivWithin_congr' (𝕜 := ℝ) h hp
  rwa [fderivWithin_eq_fderiv (uniqueDiffOn_slab _ hp) (hd p),
    fderivWithin_eq_fderiv (uniqueDiffOn_slab _ hp) differentiableAt_id, fderiv_id] at h'

namespace AmbientIsotopy

/-- The ambient spatial map at an arbitrary time parameter. -/
def timeMap (I : AmbientIsotopy) (t : ℝ) (p : Space) := I.forward (t,p)

theorem contDiff_timeMap (I : AmbientIsotopy) (t : ℝ) : ContDiff ℝ ∞ (I.timeMap t) :=
  I.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem fderiv_timeMap_apply (I : AmbientIsotopy) (t : ℝ) (p w : Space) :
    fderiv ℝ (I.timeMap t) p w = fderiv ℝ I.forward (t,p) (0,w) := by
  have h := ((hasFDerivAt_const (F := ℝ) t p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
  exact DFunLike.congr_fun (((I.smooth.differentiable (by simp) (t,p)).hasFDerivAt.comp p h).fderiv) w

theorem continuous_spaceDet_timeMap (I : AmbientIsotopy) (p : Space) :
    Continuous (fun t ↦ spaceDet (fderiv ℝ (I.timeMap t) p)) := by
  have hc (w : Space) : Continuous fun t ↦ fderiv ℝ (I.timeMap t) p w := by
    simp only [fderiv_timeMap_apply]
    exact ((I.smooth.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  unfold spaceDet orientedVolume
  fun_prop

private theorem spaceDet_ne_zero (I : AmbientIsotopy) {t : ℝ} (ht : t ∈ Icc 0 1)
    {p : Space} (hp : p ∈ slab) : spaceDet (fderiv ℝ (I.timeMap t) p) ≠ 0 := by
  let f := I.timeMap t
  let g := I.symm.timeMap t
  have hf := (I.contDiff_timeMap t).differentiable (by simp)
  have hg := (I.symm.contDiff_timeMap t).differentiable (by simp)
  have hgf : EqOn (g ∘ f) id slab := fun x hx ↦ I.left_inv t ht x hx
  have h := fderiv_eq_id hgf (hg.comp hf) hp
  rw [fderiv_comp p (hg _) (hf _)] at h
  have hv (v : Space) : fderiv ℝ g (f p) (fderiv ℝ f p v) = v := DFunLike.congr_fun h v
  have e := orientedVolume_map (fderiv ℝ g (f p)) (fderiv ℝ f p (1,0,0))
    (fderiv ℝ f p (0,1,0)) (fderiv ℝ f p (0,0,1))
  rw [hv,hv,hv] at e
  change _ = _ * spaceDet (fderiv ℝ f p) at e
  intro hzero
  rw [hzero,mul_zero] at e
  norm_num [orientedVolume] at e

/-- An ambient isotopy preserves the right-handed orientation through its endpoint on
the full closed slab. -/
theorem spaceDet_endpoint_pos (I : AmbientIsotopy) {p : Space} (hp : p ∈ slab) :
    0 < spaceDet (fderiv ℝ I.endpoint p) := by
  let f := fun t ↦ spaceDet (fderiv ℝ (I.timeMap t) p)
  have h₀ : f 0 = 1 := by
    have h : EqOn (I.timeMap 0) id slab := fun x hx ↦ I.start x hx
    dsimp only [f]
    rw [fderiv_eq_id h ((I.contDiff_timeMap 0).differentiable (by simp)) hp]
    norm_num [spaceDet,orientedVolume]
  change 0 < f 1
  by_contra! hn
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' zero_le_one (I.continuous_spaceDet_timeMap p).continuousOn
    (show 0 ∈ Icc (f 1) (f 0) from ⟨hn,h₀ ▸ zero_le_one⟩)
  exact I.spaceDet_ne_zero ht hp hz

end AmbientIsotopy

end

end Turaev94.RibbonGraphs
