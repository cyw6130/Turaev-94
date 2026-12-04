/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.TripleStack
public import Turaev94.RibbonGraphs.Soundness.YangBaxterMotion

/-!
# The three consecutive exchanges in the Yang–Baxter move

The three crossing profiles occupy the slabs of a right-associated stack.
At each exchange the depth is proportional to the original strand number.
This makes both resolutions use the same ordered depths. Near the seams,
where the depths coincide, the horizontal intervals are separated.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint

open Set CategoryTheory LateralPlacement
open scoped ContDiff Topology

noncomputable section

namespace Exchange

/-- Unit-height crossing parameter in each of the three stacked slabs. -/
def time : Fin 3 → ℝ → ℝ
  | 0, z => crossingTime (2*z)
  | 1, z => crossingTime (4*z-2)
  | 2, z => crossingTime (4*z-3)

@[fun_prop] theorem smooth_time (k : Fin 3) : ContDiff ℝ ∞ (time k) := by
  have h := contDiff_crossingTime
  fin_cases k <;> unfold time <;> fun_prop

def slot (r : Bool) (k : Fin 4) (i : Fin 3) : ℝ := ((faceSlot r k i).val : ℝ)

private theorem slot_zero (r : Bool) (i : Fin 3) : slot r 0 i = i.val := rfl
private theorem slot_three (r : Bool) (i : Fin 3) : slot r 3 i = i.rev.val := rfl

/-- Left edge of an interval between two successive slot assignments. -/
def edge (r : Bool) (k i : Fin 3) (t : ℝ) :=
  slot r k.castSucc i + 9/10 + t * (slot r k.succ i - slot r k.castSucc i)

/-- Left edge in the whole stack, indexed by its original band. -/
def position (r : Bool) (i : Fin 3) (z : ℝ) :=
  slot r 0 i + 9/10 + time 0 z * (slot r 1 i - slot r 0 i) +
    time 1 z * (slot r 2 i - slot r 1 i) + time 2 z * (slot r 3 i - slot r 2 i)

@[fun_prop] theorem smooth_position (r : Bool) (i : Fin 3) : ContDiff ℝ ∞ (position r i) := by
  unfold position
  fun_prop

def liftHeight (z : ℝ) :=
  time 0 z * (1-time 0 z) + time 1 z * (1-time 1 z) + time 2 z * (1-time 2 z)

@[fun_prop] theorem smooth_liftHeight : ContDiff ℝ ∞ liftHeight := by unfold liftHeight; fun_prop

def slabInterval : Fin 3 → Set ℝ
  | 0 => Iic (1/2)
  | 1 => Icc (1/2) (3/4)
  | 2 => Ici (3/4)

/-- Reading the coordinates inside any of the three binary stacking intervals. -/
theorem at_stage (r : Bool) (k : Fin 3) (i : Fin 3) (z : ℝ)
    (h : z ∈ slabInterval k) :
    position r i z = edge r k i (time k z) ∧ liftHeight z = time k z * (1-time k z) := by
  fin_cases k
  · change z ≤ 1/2 at h
    have h₁ : time 1 z = 0 := crossingTime_bottom (by linarith)
    have h₂ : time 2 z = 0 := crossingTime_bottom (by linarith)
    simp [position,edge,liftHeight,h₁,h₂]
  · change 1/2 ≤ z ∧ z ≤ 3/4 at h
    have h₀ : time 0 z = 1 := crossingTime_top (by linarith [h.1])
    have h₂ : time 2 z = 0 := crossingTime_bottom (by linarith [h.2])
    simp [position,edge,liftHeight,h₀,h₂]
    ring
  · change 3/4 ≤ z at h
    have h₀ : time 0 z = 1 := crossingTime_top (by linarith)
    have h₁ : time 1 z = 1 := crossingTime_top (by linarith)
    simp [position,edge,liftHeight,h₀,h₁]
    ring

theorem time_mem (k : Fin 3) (z : ℝ) : time k z ∈ Icc 0 1 := by
  fin_cases k <;> exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem exists_stage (z : ℝ) : ∃ k : Fin 3,
    z ∈ slabInterval k := by
  rcases le_total z (1/2) with h|h
  · exact ⟨0,h⟩
  rcases le_total z (3/4) with t|t
  · exact ⟨1,h,t⟩
  · exact ⟨2,t⟩

theorem liftHeight_nonneg (z : ℝ) : 0 ≤ liftHeight z := by
  obtain ⟨k,h⟩ := exists_stage z
  rw [(at_stage false k 0 z h).2]
  exact mul_nonneg (time_mem k z).1 (sub_nonneg.mpr (time_mem k z).2)

private theorem adjacent (r : Bool) (k i : Fin 3) :
    |slot r k.succ i - slot r k.castSucc i| ≤ 1 := by
  cases r <;> fin_cases k <;> fin_cases i <;> norm_num [slot,faceSlot,Equiv.swap_apply_def,Fin.rev]

private theorem separated_near_slot (r : Bool) (k : Fin 4) {x : Fin 3 → ℝ}
    (h : ∀ i, |x i - (slot r k i + 9/10)| ≤ 1/4) :
    Pairwise fun i j ↦ x i + 1/5 < x j ∨ x j + 1/5 < x i := by
  intro i j hij
  have ne : (faceSlot r k i).val ≠ (faceSlot r k j).val :=
    fun e ↦ hij ((faceSlot r k).injective (Fin.ext e))
  obtain lt | lt := lt_or_gt_of_ne ne
  · left
    have hs : slot r k i + 1 ≤ slot r k j := by unfold slot; exact_mod_cast lt
    linarith only [hs,(abs_le.mp (h i)).2,(abs_le.mp (h j)).1]
  · right
    have hs : slot r k j + 1 ≤ slot r k i := by unfold slot; exact_mod_cast lt
    linarith only [hs,(abs_le.mp (h j)).2,(abs_le.mp (h i)).1]

theorem separated (r : Bool) {z : ℝ} (hz : liftHeight z ≤ 1/8) :
    Pairwise fun i j ↦ position r i z + 1/5 < position r j z ∨
      position r j z + 1/5 < position r i z := by
  obtain ⟨k,hk⟩ := exists_stage z
  let t := time k z
  have ht : t ∈ Icc 0 1 := time_mem k z
  have thin : t * (1-t) ≤ 1/8 := (at_stage r k 0 z hk).2 ▸ hz
  by_cases lo : t ≤ 1/4
  · apply separated_near_slot r k.castSucc
    intro i
    rw [(at_stage r k i z hk).1]
    change |(_ + _ + t * _) - _| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (adjacent r k i) ht.1).trans (by simpa using lo)
  · have hi : 3/4 ≤ t := by
      by_contra! hu
      nlinarith [mul_nonneg (show 0 ≤ t-1/4 by linarith) (show 0 ≤ 3/4-t by linarith)]
    apply separated_near_slot r k.succ
    intro i
    rw [(at_stage r k i z hk).1]
    have eq : edge r k i t - (slot r k.succ i + 9/10) =
        -(1-t)*(slot r k.succ i - slot r k.castSucc i) := by unfold edge; ring
    rw [eq,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_mul_of_nonneg_left (adjacent r k i) (sub_nonneg.mpr ht.2)).trans (by linarith)

theorem bottom (r : Bool) (i : Fin 3) {z : ℝ} (hz : z ≤ 1/8) :
    position r i z = i.val + 9/10 ∧ liftHeight z = 0 := by
  obtain ⟨hp,hy⟩ := at_stage r 0 i z (show z ≤ 1/2 by linarith)
  have h : time 0 z = 0 := crossingTime_bottom (by linarith)
  simp [hp,hy,h,edge,slot_zero]

theorem top (r : Bool) (i : Fin 3) {z : ℝ} (hz : 15/16 ≤ z) :
    position r i z = i.rev.val + 9/10 ∧ liftHeight z = 0 := by
  obtain ⟨hp,hy⟩ := at_stage r 2 i z (show 3/4 ≤ z by linarith)
  have h : time 2 z = 1 := crossingTime_top (by linarith)
  simp [hp,hy,h,edge,slot_three]
  ring

/-- The staged three-band braid, with a product collar at each seam. -/
def strips (r : Bool) : BraidStrips 3 where
  horizontal i z := position r i z - (i.val + 9/10)
  depth i z := i.val * liftHeight z
  smooth_horizontal i := (smooth_position r i).sub contDiff_const
  smooth_depth _ := contDiff_const.mul smooth_liftHeight
  perm := Fin.revPerm
  collars := by
    refine ⟨1/16,by norm_num,by norm_num,?_,?_⟩
    · intro i z hz
      simp [(bottom r i (by linarith [hz.2] : z ≤ 1/8)).1,(bottom r i (by linarith [hz.2] : z ≤ 1/8)).2]
    · intro i z hz
      obtain ⟨hx,hy⟩ := top r i (by linarith [hz.1] : 15/16 ≤ z)
      simp only [hx,hy,mul_zero,and_true,Fin.revPerm_apply]
      ring
  separated := by
    intro i j hij z _ he
    have hn : (i.val : ℝ) ≠ j.val := fun h ↦ hij (Fin.ext (Nat.cast_injective h))
    have hzero : liftHeight z = 0 := by
      by_contra h
      exact hn (mul_right_cancel₀ h he)
    rcases separated r (hzero.trans_le (by norm_num)) hij with h|h
    · left; linarith
    · right; linarith

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- A full colored stack chart on the three original ribbons. -/
def surface (r : Bool) (a b c : SignedColor C) : ColoredRibbonSurface C [a,b,c] [c,b,a] :=
  { (tangle 0 a b c).val with
    surface := (strips r).surface (fun i ↦ strandStart (![a,b,c] i)) }

theorem chart (r : Bool) (a b c : SignedColor C) (i : Fin 3) (u z : ℝ) :
    (((surface r a b c).surface.band i).param (u,z)) =
      (position r i z + u/5, i.val * liftHeight z,z) := by
  change shiftedParam i _ _ (u,z) = _
  rw [shiftedParam_apply]
  exact Prod.ext (by change _ + (position r i z - _) = _; ring) rfl

end Exchange

end

end Turaev94.RibbonGraphs.TriplePoint
