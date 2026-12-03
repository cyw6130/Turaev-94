/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Joining collared displacement profiles across the stacking plane

The two functions may have different constants on their exterior collars.
Their common interior collar value makes the rescaled piecewise profile smooth.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

/-- A smooth height profile with specified constant values on the two exterior collars. -/
structure CollaredProfile (a b : ℝ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  collars : ∃ d > 0, (∀ z ∈ Icc 0 d, toFun z = a) ∧ ∀ z ∈ Icc (1-d) 1, toFun z = b

namespace CollaredProfile

variable {a b c u v : ℝ}

noncomputable def offset (k l : ℕ) : CollaredProfile k l where
  toFun := boundaryOffset k l
  smooth := contDiff_boundaryOffset k l
  collars := ⟨1/4,by norm_num,fun _ hz ↦ boundaryOffset_lower _ _ hz.2,
    fun _ hz ↦ boundaryOffset_upper _ _ (by linarith [hz.1])⟩

/-- Piecewise rescaling of the displacement in each half. -/
noncomputable def glueFun (f g : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z ≤ 1/2 then f (2*z) else g (2*z-1)

/-- Rescale and join two collared profiles with equal values on the seam. -/
noncomputable def stack (f : CollaredProfile a b) (g : CollaredProfile b c) : CollaredProfile a c where
  toFun := glueFun f.toFun g.toFun
  smooth := by
    obtain ⟨d,hd,_,upper⟩ := f.collars
    obtain ⟨w,hw,lower,_⟩ := g.collars
    have low : ContDiff ℝ ∞ (fun z : ℝ ↦ f.toFun (2*z)) := f.smooth.comp (contDiff_const.mul contDiff_id)
    have high : ContDiff ℝ ∞ (fun z : ℝ ↦ g.toFun (2*z-1)) := g.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases lt_trichotomy z (1/2) with h|rfl|h
    · apply low.contDiffAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_gt' (1/2 : ℝ)).mem_nhds h] with x hx
      exact ite_eq_left (le_of_lt hx)
    · apply (contDiffAt_const (c := b)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt' ((1-d)/2)).mem_nhds (show (1-d)/2 < 1/2 by linarith),
        (isOpen_gt' ((1+w)/2)).mem_nhds (show (1/2 : ℝ) < (1+w)/2 by linarith)] with x hx hy
      change (if x ≤ 1/2 then _ else _) = b
      split_ifs <;> first | apply upper | apply lower
      · exact ⟨by linarith [show (1-d)/2 < x from hx],by linarith⟩
      · exact ⟨by linarith,by linarith [show x < (1+w)/2 from hy]⟩
    · apply high.contDiffAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt' (1/2 : ℝ)).mem_nhds h] with x hx
      exact ite_eq_right (not_le.mpr hx)
  collars := by
    obtain ⟨d,hd,lower,_⟩ := f.collars
    obtain ⟨w,hw,_,upper⟩ := g.collars
    let δ := min (min d w) 1 / 4
    have hd' : 4*δ ≤ d := by dsimp [δ]; linarith [(min_le_left (min d w) 1).trans (min_le_left ..)]
    have hw' : 4*δ ≤ w := by dsimp [δ]; linarith [(min_le_left (min d w) 1).trans (min_le_right ..)]
    have h1 : 4*δ ≤ 1 := by dsimp [δ]; linarith [min_le_right (min d w) (1:ℝ)]
    refine ⟨δ,div_pos (lt_min (lt_min hd hw) zero_lt_one) (by norm_num),fun z hz ↦ ?_,fun z hz ↦ ?_⟩
    · rw [glueFun,ite_eq_left (show z ≤ 1/2 by linarith [hz.2])]
      exact lower _ ⟨by linarith [hz.1],by linarith [hz.2]⟩
    · rw [glueFun,ite_eq_right (show ¬z ≤ 1/2 by linarith [hz.1])]
      exact upper _ ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem stack_lower (f : CollaredProfile a b) (g : CollaredProfile b c) {z : ℝ} (hz : z ≤ 1) :
    (f.stack g).toFun (0+z/2) = f.toFun z := by
  change glueFun _ _ _ = _
  rw [glueFun,ite_eq_left (show 0+z/2 ≤ 1/2 by linarith),show 2*(0+z/2)=z by ring]

theorem stack_upper (f : CollaredProfile a b) (g : CollaredProfile b c) {z : ℝ} (hz : 0 ≤ z) :
    (f.stack g).toFun (1/2+z/2) = g.toFun z := by
  change glueFun _ _ _ = _
  rcases hz.eq_or_lt with rfl|hz
  · obtain ⟨d,hd,_,hi⟩ := f.collars
    obtain ⟨w,hw,lo,_⟩ := g.collars
    norm_num [glueFun]
    exact (hi 1 ⟨by linarith,le_rfl⟩).trans (lo 0 ⟨le_rfl,hw.le⟩).symm
  · rw [glueFun,ite_eq_right (show ¬1/2+z/2 ≤ 1/2 by linarith),show 2*(1/2+z/2)-1=z by ring]

end CollaredProfile

end Turaev94.RibbonGraphs

