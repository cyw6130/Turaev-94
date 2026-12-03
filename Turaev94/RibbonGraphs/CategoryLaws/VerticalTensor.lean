/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Elementary
public import Turaev94.RibbonGraphs.Juxtaposition
import Turaev94.RibbonGraphs.CategoryProofs.LateralMatching

/-!
# Juxtaposition of vertical tangles

Constant translation by the length of the first word puts each rectangle
over its slot in the concatenated word, with its original direction and color.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory
open LateralPlacement

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private theorem boundaryOffset_self (n : ℕ) (z : ℝ) : boundaryOffset n n z = n := by
  unfold boundaryOffset
  ring

private noncomputable def verticalPlacement {k l : ℕ} (d : Fin k → Base) (e : Fin l → Base) :
    LateralPlacement (verticalSurface d) (verticalSurface e) where
  leftShift _ := 0
  rightShift _ := k
  left_smooth := contDiff_const
  right_smooth := contDiff_const
  collars := ⟨1, zero_lt_one, fun _ _ ↦ ⟨rfl,rfl⟩, fun _ _ ↦ ⟨rfl,rfl⟩⟩
  left_side p hp := by
    obtain ⟨⟨i,hi⟩,_⟩ := (mem_verticalPieces d p).mp hp
    simpa only [boundaryOffset_self, lateralShift, add_zero] using (standardInterval_bounds i hi).2
  right_side p hp := by
    obtain ⟨⟨i,hi⟩,_⟩ := (mem_verticalPieces e p).mp hp
    simp only [boundaryOffset_self, lateralShift]
    linarith [(standardInterval_bounds i hi).1]

/-- The vertical tangle of the concatenation itself realizes the tensor of two identities. -/
theorem isJuxtaposition_verticalTangle (s t : List (SignedColor C)) :
    IsJuxtaposition (verticalTangle s).val (verticalTangle t).val (verticalTangle (s ++ t)).val := by
  let d (i : Fin s.length) := strandStart s[i]
  let e (i : Fin t.length) := strandStart t[i]
  let f (i : Fin (s ++ t).length) := strandStart (s ++ t)[i]
  let b : Fin s.length ⊕ Fin t.length ≃ Fin (s ++ t).length :=
    finSumFinEquiv.trans (finCongr List.length_append.symm)
  have right_val (i : Fin t.length) : (b (.inr i)).val = s.length + i.val := rfl
  let q := Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0)
  refine ⟨{ placement := verticalPlacement d e, bands := b, annuli := q, coupons := q
            support_eq := ?_, left := ?_, right := ?_ }⟩
  · ext ⟨x,y,z⟩
    change (x,y,z) ∈ (verticalPieces f).support ↔
      (x,y,z) ∈ lateralShift (fun _ ↦ 0) '' (verticalPieces d).support ∪
        lateralShift (fun _ ↦ (s.length : ℝ)) '' (verticalPieces e).support
    simp only [mem_union, mem_shifted_image, sub_zero, mem_verticalPieces, ← or_and_right]
    apply and_congr_left
    intro _
    rw [List.length_append]
    exact (standardInterval_append s.length t.length x y z).symm
  · refine { band := ?_, start := ?_, band_color := ?_,
             annulus := fun i ↦ i.elim0, direction := fun i ↦ i.elim0,
             annulus_color := fun i ↦ i.elim0, coupon := fun i ↦ i.elim0,
             attachments := fun i ↦ i.elim0, boundary := fun i ↦ i.elim0, color := fun i ↦ i.elim0 }
    · rintro i ⟨x,y⟩ _
      change Fin s.length at i
      change rectangleParam (b (.inl i)) (x,y) = lateralShift (fun _ ↦ 0) (rectangleParam i (x,y))
      simp only [rectangleParam_apply, lateralShift, add_zero]
      rfl
    · intro i
      change Fin s.length at i
      have hi : i.val < (s ++ t).length := (b (.inl i)).isLt
      change strandStart (s ++ t)[i.val] = strandStart s[i]
      rw [List.getElem_append_left i.isLt]
      rfl
    · intro i
      change Fin s.length at i
      have hi : i.val < (s ++ t).length := (b (.inl i)).isLt
      change strandColor (s ++ t)[i.val] = strandColor s[i]
      rw [List.getElem_append_left i.isLt]
      rfl
  · refine { band := ?_, start := ?_, band_color := ?_,
             annulus := fun i ↦ i.elim0, direction := fun i ↦ i.elim0,
             annulus_color := fun i ↦ i.elim0, coupon := fun i ↦ i.elim0,
             attachments := fun i ↦ i.elim0, boundary := fun i ↦ i.elim0, color := fun i ↦ i.elim0 }
    · rintro i ⟨x,y⟩ _
      change Fin t.length at i
      change rectangleParam (b (.inr i)) (x,y) =
        lateralShift (fun _ ↦ (s.length : ℝ)) (rectangleParam i (x,y))
      simp only [rectangleParam_apply, lateralShift, Prod.mk.injEq, and_true]
      rw [right_val, Nat.cast_add]
      ring
    · intro i
      change Fin t.length at i
      have hi : s.length + i.val < (s ++ t).length := (b (.inr i)).isLt
      change strandStart (s ++ t)[s.length + i.val] = strandStart t[i]
      simp [List.getElem_append_right]
    · intro i
      change Fin t.length at i
      have hi : s.length + i.val < (s ++ t).length := (b (.inr i)).isLt
      change strandColor (s ++ t)[s.length + i.val] = strandColor t[i]
      simp [List.getElem_append_right]

/-- Every placement of the two vertical tangles gives the identity class on the concatenation. -/
theorem IsJuxtaposition.verticalTangle_isotopyClass_eq (s t : List (SignedColor C))
    {L : ColoredRibbonSurface C (s ++ t) (s ++ t)}
    (h : IsJuxtaposition (verticalTangle s).val (verticalTangle t).val L) :
    L.isotopyClass = (verticalTangle (s ++ t)).val.isotopyClass :=
  h.isotopyClass_eq (isJuxtaposition_verticalTangle s t)

end Turaev94.RibbonGraphs

