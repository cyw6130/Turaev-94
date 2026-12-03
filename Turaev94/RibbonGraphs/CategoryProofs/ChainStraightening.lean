/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainHeight
import Turaev94.RibbonGraphs.CategoryProofs.ChainFiber

/-!
# A prescribed uniform longitudinal speed on free collars

The inverse of the increasing height parameter is a reparametrization independently
on every longitudinal fiber. Compactness gives a whole parameter strip on which
physical height has the prescribed speed, uniformly in the width coordinate.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set
open scoped ContDiff

/-- Straighten a free end with any sufficiently large target speed. The returned
map takes the new inward parameter to the old one, fixes the far half of every
fiber, and has strictly positive longitudinal derivative on the entire square. -/
theorem exists_freeEnd_height_reparam (G : RibbonSurface k l) (e : Base)
    (i : Fin (e.slots k l)) :
    ∃ M > 0, ∀ c ≥ M, ∃ (g : ℝ × ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ g ∧
      ∀ x ∈ Icc (0:ℝ) 1, BijOn (fun t ↦ g (x,t)) (Icc 0 1) (Icc 0 1) ∧
        (∀ t ∈ Icc (0:ℝ) 1, 0 < deriv (fun z ↦ g (x,z)) t) ∧
        (∀ t ∈ Icc (0:ℝ) δ, G.inwardHeight e i (x,g (x,t)) = c*t) ∧
        ∀ t ∈ Icc (1/2 : ℝ) 1, g (x,t) = t := by
  obtain ⟨M,hM,params⟩ := exists_increasing_collar_parameter
    (G.contDiff_inwardHeight e i) (G.inwardHeight_zero e i) (G.deriv_inwardHeight_pos e i)
  refine ⟨M,hM,fun c hc ↦ ?_⟩
  obtain ⟨f,d,hd,hf,pos,low,high⟩ := params c hc
  have f₀ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f (x,0) = 0 := by
    rw [low x 0 hd.le,G.inwardHeight_zero e i x hx,zero_div]
  obtain ⟨g,hg,inv⟩ := exists_smooth_interval_family_inverse hf f₀
    (fun x _ ↦ high x 1 (by norm_num)) pos
  have g₀ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : g (x,0) = 0 := by
    have left := (inv x hx).2.1 (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    dsimp only at left
    rwa [f₀ x hx] at left
  obtain ⟨w,hw,hgsmall⟩ := exists_pos_strip_subset (isOpen_lt hg.continuous continuous_const)
    (fun x hx ↦ (g₀ x hx).symm ▸ hd)
  refine ⟨g,min w 1,lt_min hw zero_lt_one,hg, fun x hx ↦ ?_⟩
  obtain ⟨bij,left,right,vpos⟩ := inv x hx
  refine ⟨bij,vpos,?_,?_⟩
  · intro t ht
    have hlt : g (x,t) < d := hgsmall x hx t ⟨ht.1,ht.2.trans (min_le_left ..)⟩
    have at_t := right (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.trans (min_le_right ..)⟩)
    dsimp only at at_t
    rw [low x _ hlt.le] at at_t
    exact ((div_eq_iff (hM.trans_le hc).ne').mp at_t).trans (mul_comm t c)
  · intro t ht
    have at_t := left (show t ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.1],ht.2⟩)
    dsimp only at at_t
    rwa [high x t ht.1] at at_t

end Turaev94.RibbonGraphs.RibbonSurface
