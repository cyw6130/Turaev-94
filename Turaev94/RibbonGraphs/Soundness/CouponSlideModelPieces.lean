/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelBoundary
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bands, slots and supports of the coupon slide

Number the passing band separately from the bands attached to the coupon.
The latter are flat on both sides of the move. Their lower indices skip the
first free input and their upper indices skip the last free output.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set ElementaryCoupon

abbrev BandIndex (k l : ℕ) := Option (Fin k ⊕ Fin l)

def bandIndex (k l : ℕ) : Fin (k+l+1) ≃ BandIndex k l :=
  (finSuccEquiv _).trans (Equiv.optionCongr finSumFinEquiv.symm)

/-- Slots on the lower comb start one interval to the right. -/
def combIndex {k l : ℕ} : Fin k ⊕ Fin l → Fin (k+1) ⊕ Fin l :=
  Sum.map Fin.succ id

theorem combIndex_injective (k l : ℕ) : Function.Injective (@combIndex k l) := by
  rintro (i|i) (j|j) h <;> simp [combIndex] at h ⊢ <;> assumption

/-- Full bijection from band ends to the external ports and incident slots. -/
def ports (k l : ℕ) : BandIndex k l × Base ≃ Port (k+1) (l+1) 1 (fun _ ↦ slotCount k l) where
  toFun
    | (none,.bottom) => .input 0
    | (none,.top) => .output (Fin.last l)
    | (some (.inl i),.bottom) => .input i.succ
    | (some (.inl i),.top) => .coupon 0 .bottom i
    | (some (.inr i),.bottom) => .coupon 0 .top i
    | (some (.inr i),.top) => .output i.castSucc
  invFun
    | .input i => Fin.cases (none,.bottom) (fun j ↦ (some (.inl j),.bottom)) i
    | .output i => Fin.lastCases (none,.top) (fun j ↦ (some (.inr j),.top)) i
    | .coupon _ .bottom i => (some (.inl i),.top)
    | .coupon _ .top i => (some (.inr i),.bottom)
  left_inv := by
    rintro ⟨_|(i|j),(_|_)⟩ <;> simp
  right_inv := by
    intro p
    cases p with
    | input i => induction i using Fin.cases <;> simp
    | output j => induction j using Fin.lastCases <;> simp
    | coupon q e i => obtain rfl : q = 0 := Subsingleton.elim _ _; cases e <;> rfl

def combSlot (k l : ℕ) : (e : Base) → Fin (slotCount k l e) → AttachmentInterval
  | .bottom, i => slot (k+1) l .bottom i.succ
  | .top, j => slot (k+1) l .top j

def chart {k l : ℕ} (early : Bool) (sign : CrossingSign) (dirs : BandIndex k l → Base) :
    BandIndex k l → Band
  | none => passBand k l early sign (dirs none)
  | some j => ⟨(boxes (combIndex j)).rectangle, dirs (some j)⟩

def pieces (k l : ℕ) (early : Bool) (sign : CrossingSign) (dirs : BandIndex k l → Base) : RibbonPieces where
  bands := k+l+1
  annuli := 0
  coupons := 1
  band b := chart early sign dirs (bandIndex k l b)
  annulus := Fin.elim0
  coupon _ := ⟨(couponBox (k+1) l).rectangle⟩

def flatSupport (k l : ℕ) : Set Space :=
  (⋃ j : Fin k ⊕ Fin l, (boxes (combIndex j)).rectangle.support) ∪ (couponBox (k+1) l).rectangle.support

theorem isCompact_flatSupport (k l : ℕ) : IsCompact (flatSupport k l) :=
  (isCompact_iUnion (fun _ ↦ SmoothPatch.isCompact_support _)).union (SmoothPatch.isCompact_support _)

theorem flatSupport_planar (k l : ℕ) {p : Space} (hp : p ∈ flatSupport k l) : p.2.1 = 0 := by
  rcases hp with h|h
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact ((boxes (combIndex j)).mem_support_iff p).mp hj |>.2.1
  · exact ((mem_couponBox _ _ p).mp h).2.1

theorem support_pieces (k l : ℕ) (early : Bool) (sign : CrossingSign) (dirs : BandIndex k l → Base) :
    (pieces k l early sign dirs).support =
      (passBand k l early sign (dirs none)).support ∪ flatSupport k l := by
  ext p
  simp only [pieces, RibbonPieces.support, mem_union, mem_iUnion, IsEmpty.exists_iff, or_false,
    exists_const, flatSupport]
  rw [← (bandIndex k l).surjective.exists (p := fun j ↦ p ∈ (chart early sign dirs j).support)]
  constructor
  · rintro (⟨_|j,h⟩|h)
    · exact .inl h
    · exact .inr (.inl ⟨j,h⟩)
    · exact .inr (.inr h)
  · rintro (h|⟨j,h⟩|h)
    · exact .inl ⟨none,h⟩
    · exact .inl ⟨some j,h⟩
    · exact .inr h

private theorem flatSupport_bottom (k l : ℕ) {p : Space} (hz : p.2.2 ≤ 1/12) :
    p ∈ flatSupport k l ↔ ∃ i : Fin k, p ∈ standardInterval i.succ p.2.2 ∧ 0 ≤ p.2.2 := by
  constructor
  · rintro (hx|hq)
    · obtain ⟨i|j,h⟩ := mem_iUnion.mp hx
      · obtain ⟨hs,ho,_⟩ := (box_support i.succ .bottom p).mp h
        exact ⟨i,hs,ho⟩
      · have ho := ((box_support j .top p).mp h).2.1
        change 2/3 ≤ p.2.2 at ho
        linarith
    · linarith [((mem_couponBox _ _ p).mp hq).2.2.1]
  · rintro ⟨i,hi,ho⟩
    exact .inl (mem_iUnion.mpr ⟨.inl i, (box_support i.succ .bottom p).mpr ⟨hi,ho,by change p.2.2 ≤ 1/3; linarith⟩⟩)

private theorem flatSupport_top (k l : ℕ) {p : Space} (hz : 11/12 ≤ p.2.2) :
    p ∈ flatSupport k l ↔ ∃ i : Fin l, p ∈ standardInterval i p.2.2 ∧ p.2.2 ≤ 1 := by
  constructor
  · rintro (hx|hq)
    · obtain ⟨i|j,h⟩ := mem_iUnion.mp hx
      · have ho := ((box_support i.succ .bottom p).mp h).2.2
        change p.2.2 ≤ 1/3 at ho
        linarith
      · obtain ⟨hs,_,ho⟩ := (box_support j .top p).mp h
        exact ⟨j,hs,ho⟩
    · linarith [((mem_couponBox _ _ p).mp hq).2.2.2]
  · rintro ⟨i,hi,ho⟩
    exact .inl (mem_iUnion.mpr ⟨.inr i, (box_support i .top p).mpr ⟨hi,by change 2/3 ≤ p.2.2; linarith,ho⟩⟩)

theorem passBand_disjoint_flatSupport (k l : ℕ) (early : Bool) (sign : CrossingSign) (dir : Base) :
    Disjoint (passBand k l early sign dir).support (flatSupport k l) := by
  rw [disjoint_left]
  intro p h hp
  obtain ⟨hm,_⟩ := (mem_shiftedBand_iff ..).mp h
  have hy := flatSupport_planar k l hp
  simp only [standardInterval, mem_ofPred_eq, Fin.val_zero, Nat.cast_zero, zero_add] at hm
  by_cases lo : p.2.2 ≤ 1/12
  · obtain ⟨i,hi,_⟩ := (flatSupport_bottom k l lo).mp hp
    have hn : (1 : ℝ) ≤ i.succ.val := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    linarith only [hi.1.1, hn, hm.1.2, passOffset_le_zero k l early lo]
  by_cases top : 11/12 ≤ p.2.2
  · obtain ⟨i,hi,_⟩ := (flatSupport_top k l top).mp hp
    have hn : (i.val : ℝ) + 1 ≤ l := by exact_mod_cast i.isLt
    linarith only [hi.1.2, hn, hm.1.1, le_passOffset k l early top]
  have hd : depth sign p.2.2 = lane sign := by
    rw [depth, LateralPlacement.profile_middle (by norm_num) (by linarith) (by linarith), mul_one]
  have he := hm.2.1
  rw [hy,hd] at he
  cases sign <;> norm_num [lane] at he

theorem passBand_collar (k l : ℕ) (early : Bool) (sign : CrossingSign) (dir : Base) (e : Base)
    {p : Space} (hz : p.2.2 ∈ (match e with | .bottom => Icc (0:ℝ) (1/48) | .top => Icc (1-1/48) 1)) :
    p ∈ (passBand k l early sign dir).support ↔
      p ∈ (match e with | .bottom => standardInterval (0 : Fin (k+1)) p.2.2
                        | .top => standardInterval (Fin.last l) p.2.2) := by
  cases e with
  | bottom =>
    rw [passBand, mem_shiftedBand_iff, passOffset_bottom k l early hz.2]
    simp only [depth, LateralPlacement.profile_lower (by norm_num : (0 : ℝ) < 1/12)
      (by linarith [hz.2] : p.2.2 ≤ (1/12)/2), mul_zero, sub_zero,
      and_iff_left (show p.2.2 ∈ Icc (0:ℝ) 1 from ⟨hz.1, by linarith [hz.2]⟩)]
    rfl
  | top =>
    rw [passBand, mem_shiftedBand_iff, passOffset_top k l early hz.1]
    simp only [depth, LateralPlacement.profile_upper (by norm_num : (0 : ℝ) < 1/12)
      (by linarith [hz.1] : 1-(1/12)/2 ≤ p.2.2), mul_zero, sub_zero,
      and_iff_left (show p.2.2 ∈ Icc (0:ℝ) 1 from ⟨by linarith [hz.1], hz.2⟩)]
    simp only [standardInterval, mem_ofPred_eq, Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_last,
      mem_Icc, and_congr_left_iff]
    intros
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith


theorem pieces_collar (k l : ℕ) (early : Bool) (sign : CrossingSign) (dirs : BandIndex k l → Base)
    {p : Space} :
    (p.2.2 ∈ Icc (0:ℝ) (1/48) → (p ∈ (pieces k l early sign dirs).support ↔
      ∃ i : Fin (k+1), p ∈ standardInterval i p.2.2)) ∧
    (p.2.2 ∈ Icc (1-1/48 : ℝ) 1 → (p ∈ (pieces k l early sign dirs).support ↔
      ∃ i : Fin (l+1), p ∈ standardInterval i p.2.2)) := by
  rw [support_pieces]
  constructor
  · intro hz
    rw [mem_union, passBand_collar k l early sign _ .bottom hz,
      flatSupport_bottom k l (by linarith [hz.2])]
    simp only [hz.1, and_true]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨0,h⟩) (fun ⟨i,hi⟩ ↦ ⟨i.succ,hi⟩), fun ⟨i,hi⟩ ↦
      Fin.cases (motive := fun j ↦ p ∈ standardInterval j p.2.2 → _) Or.inl (fun j hj ↦ Or.inr ⟨j,hj⟩) i hi⟩
  · intro hz
    rw [mem_union, passBand_collar k l early sign _ .top hz, flatSupport_top k l (by linarith [hz.1])]
    simp only [hz.2, and_true]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨Fin.last l,h⟩) (fun ⟨i,hi⟩ ↦ ⟨i.castSucc,hi⟩), fun ⟨i,hi⟩ ↦
      Fin.lastCases (motive := fun j ↦ p ∈ standardInterval j p.2.2 → _) Or.inl (fun j hj ↦ Or.inr ⟨j,hj⟩) i hi⟩

end Turaev94.RibbonGraphs.CouponSlide
