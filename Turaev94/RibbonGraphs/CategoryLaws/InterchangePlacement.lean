/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.StackedProfiles
public import Turaev94.RibbonGraphs.Stacking

/-!
# A common placement for the two orders of stacking and juxtaposition

The layer separators can occur at different horizontal positions. One
global shear moves their joined profile onto the separator of the two
vertical stacks. This same correction works on both columns.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

variable {G : RibbonSurface k l} {H : RibbonSurface l m} {U : RibbonSurface n o} {V : RibbonSurface o p}

private noncomputable def leftProf (A : LateralPlacement G U) : CollaredProfile 0 0 :=
  ⟨A.leftShift,A.left_smooth,by
    obtain ⟨d,hd,h,h'⟩ := A.collars
    exact ⟨d,hd,fun z hz ↦ (h z hz).1, fun z hz ↦ (h' z hz).1⟩⟩

private noncomputable def rightProf (A : LateralPlacement G U) : CollaredProfile k l :=
  ⟨A.rightShift,A.right_smooth,by
    obtain ⟨d,hd,h,h'⟩ := A.collars
    exact ⟨d,hd,fun z hz ↦ (h z hz).2, fun z hz ↦ (h' z hz).2⟩⟩

/-- A global shear intertwines the two layer placements with one placement of the two stacks. -/
theorem exists_interchange_placement (A : LateralPlacement G U) (B : LateralPlacement H V)
    (L : RibbonSurface k m) (N : RibbonSurface n p)
    (hl : L.support = stackedSupport G H) (hn : N.support = stackedSupport U V) :
    ∃ (P : LateralPlacement L N) (d : ℝ → ℝ), ContDiff ℝ ∞ d ∧ d 0 = 0 ∧ d 1 = 0 ∧
      ∀ x ∈ slab,
        lateralShift d (compressHeight 0 (lateralShift A.leftShift x)) = lateralShift P.leftShift (compressHeight 0 x) ∧
        lateralShift d (compressHeight 0 (lateralShift A.rightShift x)) = lateralShift P.rightShift (compressHeight 0 x) ∧
        lateralShift d (compressHeight (1/2) (lateralShift B.leftShift x)) = lateralShift P.leftShift (compressHeight (1/2) x) ∧
        lateralShift d (compressHeight (1/2) (lateralShift B.rightShift x)) = lateralShift P.rightShift (compressHeight (1/2) x) := by
  let f := (leftProf A).stack (leftProf B)
  let g := (rightProf A).stack (rightProf B)
  let off := (CollaredProfile.offset k l).stack (CollaredProfile.offset l m)
  let d := boundaryOffset k m - off.toFun
  have smooth : ContDiff ℝ ∞ d := (contDiff_boundaryOffset ..).sub off.smooth
  obtain ⟨a,ha,al,au⟩ := f.collars
  obtain ⟨b,hb,bl,bu⟩ := g.collars
  obtain ⟨c,hc,cl,cu⟩ := off.collars
  let w := min (min a b) (min c (1/4))
  have wa : w ≤ a := (min_le_left ..).trans (min_le_left ..)
  have wb : w ≤ b := (min_le_left ..).trans (min_le_right ..)
  have wc : w ≤ c := (min_le_right ..).trans (min_le_left ..)
  have wd : w ≤ 1/4 := (min_le_right ..).trans (min_le_right ..)
  have pos : 0 < w := lt_min (lt_min ha hb) (lt_min hc (by norm_num))
  have low (z : ℝ) (hz : z ∈ Icc 0 w) : d z = 0 := by
    change boundaryOffset k m z - off.toFun z = 0
    rw [boundaryOffset_lower _ _ (hz.2.trans wd),cl _ ⟨hz.1,hz.2.trans wc⟩,sub_self]
  have high (z : ℝ) (hz : z ∈ Icc (1-w) 1) : d z = 0 := by
    change boundaryOffset k m z - off.toFun z = 0
    rw [boundaryOffset_upper _ _ (by linarith [hz.1]),cu _ ⟨by linarith [hz.1],hz.2⟩,sub_self]
  have fl (z : ℝ) (h : z ≤ 1) : f.toFun (0+z/2) = A.leftShift z := CollaredProfile.stack_lower _ _ h
  have fu (z : ℝ) (h : 0 ≤ z) : f.toFun (1/2+z/2) = B.leftShift z := CollaredProfile.stack_upper _ _ h
  have gl (z : ℝ) (h : z ≤ 1) : g.toFun (0+z/2) = A.rightShift z := CollaredProfile.stack_lower _ _ h
  have gu (z : ℝ) (h : 0 ≤ z) : g.toFun (1/2+z/2) = B.rightShift z := CollaredProfile.stack_upper _ _ h
  have ol (z : ℝ) (h : z ≤ 1) : off.toFun (0+z/2) = boundaryOffset k l z := CollaredProfile.stack_lower _ _ h
  have ou (z : ℝ) (h : 0 ≤ z) : off.toFun (1/2+z/2) = boundaryOffset l m z := CollaredProfile.stack_upper _ _ h
  let P : LateralPlacement L N := {
    leftShift := f.toFun+d, rightShift := g.toFun+d
    left_smooth := f.smooth.add smooth, right_smooth := g.smooth.add smooth
    collars := ⟨w,pos,fun z hz ↦ by
      simp only [Pi.add_apply,low z hz,add_zero]
      exact ⟨al _ ⟨hz.1,hz.2.trans wa⟩,bl _ ⟨hz.1,hz.2.trans wb⟩⟩,
      fun z hz ↦ by
        simp only [Pi.add_apply,high z hz,add_zero]
        exact ⟨au _ ⟨by linarith [hz.1],hz.2⟩,bu _ ⟨by linarith [hz.1],hz.2⟩⟩⟩
    left_side := by
      intro x hx
      rw [hl] at hx
      obtain ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ := hx
      · have hz := (G.in_slab _ hx).2
        simp only [lateralShift,compressHeight,Pi.add_apply,d,Pi.sub_apply,fl _ hz,ol _ hz]
        have h := A.left_side x hx
        change x.1 + A.leftShift x.2.2 < _ at h
        linarith
      · have hz := (H.in_slab _ hx).1
        simp only [lateralShift,compressHeight,Pi.add_apply,d,Pi.sub_apply,fu _ hz,ou _ hz]
        have h := B.left_side x hx
        change x.1 + B.leftShift x.2.2 < _ at h
        linarith
    right_side := by
      intro x hx
      rw [hn] at hx
      obtain ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ := hx
      · have hz := (U.in_slab _ hx).2
        simp only [lateralShift,compressHeight,Pi.add_apply,d,Pi.sub_apply,gl _ hz,ol _ hz]
        have h := A.right_side x hx
        change _ < x.1 + A.rightShift x.2.2 at h
        linarith
      · have hz := (V.in_slab _ hx).1
        simp only [lateralShift,compressHeight,Pi.add_apply,d,Pi.sub_apply,gu _ hz,ou _ hz]
        have h := B.right_side x hx
        change _ < x.1 + B.rightShift x.2.2 at h
        linarith }
  refine ⟨P,d,smooth,low 0 ⟨le_rfl,pos.le⟩,high 1 ⟨by linarith,le_rfl⟩,fun x hx ↦ ?_⟩
  simp only [P,lateralShift,compressHeight,Pi.add_apply,fl _ hx.2,gl _ hx.2,fu _ hx.1,gu _ hx.1,add_assoc,and_self]

end Turaev94.RibbonGraphs

