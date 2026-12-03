/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Compatible placements of three graphs

Anchor the first and last separators to the two binary placements. After
regrouping, the middle graph has moved by one boundary-fixing shear, and
the same displacement relates each of the two outside graphs.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u v w : List (SignedColor C)}
  {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C t u} {K : ColoredRibbonSurface C v w}
  {GH : ColoredRibbonSurface C (r++t) (s++u)} {HK : ColoredRibbonSurface C (t++v) (u++w)}

/-- Construct the two outer placements so that a single global shear relates every piece. -/
theorem exists_associative_placements (A : Juxtaposition G H GH) (B : Juxtaposition H K HK)
    (hA : ∀ z, boundaryOffset r.length s.length z ≤ A.placement.rightShift z)
    (hB : ∀ z, B.placement.leftShift z ≤ 0) :
    ∃ (P : LateralPlacement GH.surface K.surface) (Q : LateralPlacement G.surface HK.surface)
      (d : ℝ → ℝ), ContDiff ℝ ∞ d ∧ d 0 = 0 ∧ d 1 = 0 ∧
      A.placement.leftShift + (P.leftShift + d) = Q.leftShift ∧
      A.placement.rightShift + (P.leftShift + d) = B.placement.leftShift + Q.rightShift ∧
      P.rightShift + d = B.placement.rightShift + Q.rightShift := by
  let f := boundaryOffset r.length s.length
  let g := boundaryOffset t.length u.length
  let d := A.placement.rightShift - B.placement.leftShift - f
  have hd : ContDiff ℝ ∞ d := (A.placement.right_smooth.sub B.placement.left_smooth).sub (contDiff_boundaryOffset ..)
  have db (z : ℝ) : 0 ≤ d z := by
    change 0 ≤ A.placement.rightShift z - B.placement.leftShift z - f z
    have h : f z ≤ _ := hA z
    linarith [hB z]
  have total (z : ℝ) : boundaryOffset (r++t).length (s++u).length z = f z + g z := by
    simp only [List.length_append,boundaryOffset,f,g,Nat.cast_add]
    ring
  obtain ⟨a,ha,al,au⟩ := A.placement.collars
  obtain ⟨b,hb,bl,bu⟩ := B.placement.collars
  let width := min (min a b) (1/4)
  have wa : width ≤ a := (min_le_left ..).trans (min_le_left ..)
  have wb : width ≤ b := (min_le_left ..).trans (min_le_right ..)
  have wq : width ≤ 1/4 := min_le_right ..
  have pos : 0 < width := lt_min (lt_min ha hb) (by norm_num)
  have low (z : ℝ) (hz : z ∈ Icc 0 width) :
      d z = 0 ∧ f z = r.length ∧ A.placement.leftShift z = 0 ∧ B.placement.rightShift z = t.length := by
    obtain ⟨hl,hr⟩ := al z ⟨hz.1,hz.2.trans wa⟩
    obtain ⟨hl',hr'⟩ := bl z ⟨hz.1,hz.2.trans wb⟩
    have h : f z = _ := boundaryOffset_lower r.length s.length (hz.2.trans wq)
    exact ⟨by simp [d,hr,hl',h],h,hl,hr'⟩
  have high (z : ℝ) (hz : z ∈ Icc (1-width) 1) :
      d z = 0 ∧ f z = s.length ∧ A.placement.leftShift z = 0 ∧ B.placement.rightShift z = u.length := by
    obtain ⟨hl,hr⟩ := au z ⟨by linarith [hz.1],hz.2⟩
    obtain ⟨hl',hr'⟩ := bu z ⟨by linarith [hz.1],hz.2⟩
    have h : f z = _ := boundaryOffset_upper r.length s.length (z := z) (by linarith [hz.1])
    exact ⟨by simp [d,hr,hl',h],h,hl,hr'⟩
  let P : LateralPlacement GH.surface K.surface := {
    leftShift := -d, rightShift := f + B.placement.rightShift
    left_smooth := hd.neg, right_smooth := (contDiff_boundaryOffset ..).add B.placement.right_smooth
    collars := by
      refine ⟨width,pos,fun z hz ↦ ?_,fun z hz ↦ ?_⟩
      · obtain ⟨hd,hf,_,hb⟩ := low z hz
        simp [hd,hf,hb]
      · obtain ⟨hd,hf,_,hb⟩ := high z hz
        simp [hd,hf,hb]
    left_side := by
      intro p hp
      rw [A.support_eq] at hp
      obtain ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ := hp
      · change p.1 + A.placement.leftShift _ + -d _ < _ + _
        rw [total]
        have h := A.placement.left_side p hp
        change p.1 + A.placement.leftShift _ < f p.2.2 + 1/2 at h
        change p.1 + A.placement.leftShift p.2.2 + -d p.2.2 < f p.2.2 + g p.2.2 + 1/2
        have gn : 0 ≤ g p.2.2 := boundaryOffset_nonneg ..
        linarith [db p.2.2]
      · change p.1 + A.placement.rightShift _ + -d _ < _ + _
        rw [total]
        have h := B.placement.left_side p hp
        change p.1 + B.placement.leftShift _ < g p.2.2 + 1/2 at h
        change p.1 + _ + -(A.placement.rightShift p.2.2 - B.placement.leftShift p.2.2 - f p.2.2) < f p.2.2 + g p.2.2 + 1/2
        linarith
    right_side := by
      intro p hp
      change _ + 1/2 < p.1 + (f p.2.2 + B.placement.rightShift p.2.2)
      rw [total]
      have h := B.placement.right_side p hp
      change g p.2.2 + 1/2 < p.1 + B.placement.rightShift _ at h
      linarith }
  let Q : LateralPlacement G.surface HK.surface := {
    leftShift := A.placement.leftShift, rightShift := d + f
    left_smooth := A.placement.left_smooth, right_smooth := hd.add (contDiff_boundaryOffset ..)
    collars := by
      refine ⟨width,pos,fun z hz ↦ ?_,fun z hz ↦ ?_⟩
      · obtain ⟨hd,hf,ha,_⟩ := low z hz
        simp [hd,hf,ha]
      · obtain ⟨hd,hf,ha,_⟩ := high z hz
        simp [hd,hf,ha]
    left_side := A.placement.left_side
    right_side := by
      intro p hp
      rw [B.support_eq] at hp
      obtain ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ := hp
      · change f p.2.2 + 1/2 < p.1 + B.placement.leftShift _ +
          ((A.placement.rightShift p.2.2 - B.placement.leftShift p.2.2 - f p.2.2) + f p.2.2)
        have h := A.placement.right_side p hp
        change f p.2.2 + 1/2 < p.1 + A.placement.rightShift _ at h
        linarith
      · change f p.2.2 + 1/2 < p.1 + B.placement.rightShift p.2.2 + (d p.2.2 + f p.2.2)
        have h := B.placement.right_side p hp
        change g p.2.2 + 1/2 < p.1 + B.placement.rightShift _ at h
        have gn : 0 ≤ g p.2.2 := boundaryOffset_nonneg ..
        linarith [db p.2.2] }
  refine ⟨P,Q,d,hd,(low 0 ⟨le_rfl,pos.le⟩).1,(high 1 ⟨by linarith,le_rfl⟩).1,?_,?_,?_⟩
  · change _ + (-d + d) = _
    rw [neg_add_cancel,add_zero]
  · change A.placement.rightShift + (-d + d) = B.placement.leftShift + (d + f)
    dsimp only [d]
    abel
  · change (f + B.placement.rightShift) + d = B.placement.rightShift + (d + f)
    abel

end Turaev94.RibbonGraphs

