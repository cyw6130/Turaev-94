/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.BandCollars
import Turaev94.RibbonGraphs.CategoryProofs.CollarOrientation
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Inward velocity at a free band end

At a free base the width tangent has constant height. Regularity and the
vertical tangent plane force the longitudinal tangent to have nonzero height
velocity. The slab condition fixes its sign, including at both corners.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

/-- Sign of unit displacement from a base into the parameter interval. -/
def Base.inwardSign : Base → ℝ
  | .bottom => 1
  | .top => -1

/-- Coordinate at signed inward distance `t` from a base. -/
noncomputable def Base.atDistance (e : Base) (t : ℝ) : ℝ := e.coordinate + t*e.inwardSign

private theorem Base.atDistance_mem (e : Base) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    e.atDistance t ∈ Icc (0:ℝ) 1 := by
  cases e <;> simp only [Base.atDistance,Base.coordinate,Base.inwardSign] <;>
    constructor <;> linarith [ht.1, ht.2]

private theorem deriv_nonneg_at_left {f : ℝ → ℝ} {v : ℝ}
    (hf : HasDerivAt f v 0) (hmin : ∀ t ∈ Icc (0:ℝ) 1, f 0 ≤ f t) : 0 ≤ v := by
  apply ge_of_tendsto hf.tendsto_slope_zero_right
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hlt] with t ht ht'
  simpa only [zero_add,smul_eq_mul] using
    mul_nonneg (inv_nonneg.mpr (show 0 < t from ht).le) (sub_nonneg.mpr (hmin t ⟨ht.le,ht'.le⟩))

private theorem deriv_const_on_unit {f : ℝ → ℝ} {c v x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hd : HasDerivAt f v x) (he : ∀ y ∈ Icc (0:ℝ) 1, f y = c) : v = 0 := by
  have hzero : HasDerivWithinAt f 0 (Icc 0 1) x :=
    (hasDerivWithinAt_const x _ c).congr_of_mem he hx
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)).symm.trans
    (hzero.derivWithin (uniqueDiffOn_Icc_zero_one x hx))

namespace RibbonSurface

variable (G : RibbonSurface k l) (e : Base) (i : Fin (e.slots k l))

/-- Physical inward height as a function of width and inward parameter distance. -/
noncomputable def inwardHeight (p : ℝ × ℝ) : ℝ :=
  let b := G.freeEnd e i
  e.atDistance ((G.band b.1).param (p.1,b.2.atDistance p.2)).2.2

theorem contDiff_inwardHeight : ContDiff ℝ ∞ (G.inwardHeight e i) := by
  unfold inwardHeight Base.atDistance
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      (p.1,(G.freeEnd e i).2.coordinate+p.2*(G.freeEnd e i).2.inwardSign)) := by fun_prop
  exact contDiff_const.add ((((G.band _).smooth.comp hc).snd.snd).mul contDiff_const)

private theorem free_base_height (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ((G.band (G.freeEnd e i).1).param (x,(G.freeEnd e i).2.coordinate)).2.2 = e.coordinate := by
  have h : (G.band (G.freeEnd e i).1).param (x,(G.freeEnd e i).2.coordinate) ∈
      standardInterval i e.coordinate := (G.base_freeEnd e i) ▸
        show _ ∈ (G.band (G.freeEnd e i).1).base (G.freeEnd e i).2 from ⟨x,hx,rfl⟩
  exact h.2.2

theorem inwardHeight_zero (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : G.inwardHeight e i (x,0) = 0 := by
  simp only [inwardHeight,Base.atDistance,zero_mul,add_zero,free_base_height G e i x hx]
  cases e <;> norm_num [Base.coordinate, Base.inwardSign]

/-- Chain-rule expression for the inward speed in the signed chart coordinates. -/
theorem deriv_inwardHeight_zero (x : ℝ) :
    let b := G.freeEnd e i
    let D := fderiv ℝ (G.band b.1).param (x,b.2.coordinate)
    deriv (fun t ↦ G.inwardHeight e i (x,t)) 0 =
      (D (0,1)).2.2 * b.2.inwardSign * e.inwardSign := by
  let b := G.freeEnd e i
  let B := G.band b.1
  let D := fderiv ℝ B.param (x,b.2.coordinate)
  have hd₀ : HasDerivAt b.2.atDistance b.2.inwardSign 0 := by
    change HasDerivAt (fun t ↦ b.2.coordinate+t*b.2.inwardSign) _ 0
    simpa only [one_mul, id_eq] using ((hasDerivAt_id (0:ℝ)).mul_const b.2.inwardSign).const_add b.2.coordinate
  have hb₀ : b.2.atDistance 0 = b.2.coordinate := by simp [Base.atDistance]
  have hs' : HasFDerivAt B.param D (x,b.2.atDistance 0) := by rw [hb₀]; exact (B.smooth.differentiable (by decide) _).hasFDerivAt
  have ht := hs'.snd.snd.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk hd₀)
  have hlong : HasDerivAt (fun t ↦ G.inwardHeight e i (x,t))
      ((D (0,b.2.inwardSign)).2.2*e.inwardSign) 0 :=
    (ht.mul_const e.inwardSign).const_add e.coordinate
  rw [hlong.deriv,show ((0:ℝ),b.2.inwardSign) = b.2.inwardSign • (0,1) by simp,map_smul]
  change b.2.inwardSign * (D (0,1)).2.2 * e.inwardSign = _
  rw [mul_comm b.2.inwardSign]

/-- The width and longitudinal height tangents have the same sign in an
oriented chart of a free base. -/
theorem freeEnd_width_mul_height_pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let b := G.freeEnd e i
    let D := fderiv ℝ (G.band b.1).param (x,b.2.coordinate)
    0 < (D (1,0)).1*(D (0,1)).2.2 := by
  let b := G.freeEnd e i
  let B := G.band b.1
  let p := (x,b.2.coordinate)
  let D := fderiv ℝ B.param p
  have hp : p ∈ unitSquare := ⟨hx,by change b.2.coordinate ∈ Icc 0 1; cases b.2 <;> norm_num [Base.coordinate]⟩
  have hs := (B.smooth.differentiable (by decide) p).hasFDerivAt
  have width := hs.snd.snd.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x b.2.coordinate))
  have hz : (D (1,0)).2.2 = 0 := deriv_const_on_unit hx width (G.free_base_height e i)
  obtain ⟨d,hd,orient⟩ := G.exists_band_orientation_collar e
  have near : |(B.param p).2.2-e.coordinate| < d := by
    rw [G.free_base_height e i x hx,sub_self,abs_zero]; exact hd
  have normal := (orient b.1 (B.param p) (0,-1,0) near).mpr
    ⟨mem_image_of_mem B.param hp,by norm_num⟩
  obtain ⟨q,hq,he,vol⟩ := normal
  have heq : q = p := B.embedding hq hp he
  subst q
  change 0 < orientedVolume (D (1,0)) (D (0,1)) (0,-1,0) at vol
  simpa [orientedVolume,hz] using vol

/-- The physical inward velocity is strictly positive along the entire free base. -/
theorem deriv_inwardHeight_pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < deriv (fun t ↦ G.inwardHeight e i (x,t)) 0 := by
  let b := G.freeEnd e i
  let B := G.band b.1
  let D := fderiv ℝ B.param (x,b.2.coordinate)
  have nz : (D (0,1)).2.2 ≠ 0 :=
    right_ne_zero_of_mul (G.freeEnd_width_mul_height_pos e i x hx).ne'
  have dif : DifferentiableAt ℝ (fun t ↦ G.inwardHeight e i (x,t)) 0 :=
    ((G.contDiff_inwardHeight e i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) 0
  apply lt_of_le_of_ne (deriv_nonneg_at_left dif.hasDerivAt ?_) ?_
  · intro t ht
    rw [G.inwardHeight_zero e i x hx]
    exact (e.atDistance_mem (G.in_slab _ (G.band_subset b.1
      (mem_image_of_mem B.param (show (x,b.2.atDistance t) ∈ unitSquare from
        ⟨hx,b.2.atDistance_mem ht⟩))))).1
  · rw [G.deriv_inwardHeight_zero e i x]
    change 0 ≠ ((D (0,1)).2.2 * b.2.inwardSign)*e.inwardSign
    have ne (a : Base) : a.inwardSign ≠ 0 := by cases a <;> norm_num [Base.inwardSign]
    exact (mul_ne_zero (mul_ne_zero nz (ne _)) (ne _)).symm

end RibbonSurface

end Turaev94.RibbonGraphs
