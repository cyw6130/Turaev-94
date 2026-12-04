/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponSlide
import Turaev94.RibbonGraphs.RealizationProofs.CurlCritical

/-!
# Crossing levels of the strand in the coupon slide

In the local chart of Figure I.3.1, the moving core crosses each incident
vertical core once. The heights increase with the slot index. All the crossings
lie below the coupon for the early traverse and above it for the late traverse.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set ElementaryCoupon

private def startHeight (early : Bool) : ℝ := if early then 0 else 2/3

private theorem traverse_eq (early : Bool) (z : ℝ) :
    traverse early z = crossingTime (3 * (z - startHeight early)) := by
  cases early <;> simp [traverse, startHeight]
  congr 1
  ring

private theorem horizontal_eq (k l : ℕ) (early : Bool) (z : ℝ) :
    horizontal k l early z = -2 + (span k l + 2) * crossingTime (3 * (z - startHeight early)) := by
  rw [horizontal, traverse_eq]

private theorem argument_mem {x r : ℝ} (hr : r ∈ Ioo 0 1) (h : crossingTime x = r) :
    x ∈ Ioo (1/4) (3/4) := by
  constructor
  · by_contra! hx
    exact hr.1.ne ((crossingTime_bottom hx).symm.trans h)
  · by_contra! hx
    exact hr.2.ne (h.symm.trans (crossingTime_top hx))

/-- The unique height at which the displacement of the passing band equals
the slot index. This is where its core meets the projected vertical core. -/
theorem existsUnique_crossingHeight (k l : ℕ) (early : Bool)
    (i : Fin (if early then k else l)) :
    ∃! z : ℝ, horizontal k l early z = i.val := by
  let A := span k l + 2
  have hA : 0 < A := by dsimp [A]; linarith [span_pos k l]
  let r := ((i.val : ℝ) + 2) / A
  have hi : (i.val : ℝ) < span k l := by
    have le : i.val ≤ k+l := by exact i.isLt.le.trans (by split <;> omega)
    exact lt_of_le_of_lt (by exact_mod_cast le : (i.val : ℝ) ≤ (k : ℝ) + l)
      (by unfold span; linarith)
  have hr : r ∈ Ioo 0 1 := ⟨div_pos (by positivity) hA,
    (div_lt_one hA).mpr (by dsimp [A]; linarith)⟩
  have equiv (z : ℝ) : horizontal k l early z = i.val ↔ crossingTime (3 * (z-startHeight early)) = r := by
    rw [horizontal_eq, eq_div_iff hA.ne']
    change -2 + A * _ = _ ↔ _ * A = _
    constructor <;> intro h <;> linarith only [h, mul_comm A (crossingTime (3*(z-startHeight early)))]
  have hrange : r ∈ Icc (crossingTime (1/4)) (crossingTime (3/4)) := by
    rw [crossingTime_bottom le_rfl, crossingTime_top le_rfl]
    exact ⟨hr.1.le, hr.2.le⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (1/4:ℝ) ≤ 3/4)
    contDiff_crossingTime.continuous.continuousOn hrange
  refine ⟨startHeight early + x/3, (equiv _).mpr ?_, fun z hz ↦ ?_⟩
  · rwa [show 3 * (startHeight early + x/3 - startHeight early) = x by ring]
  · have hz' := (equiv z).mp hz
    have mem := argument_mem hr hz'
    have := Curl.crossingTime_strictMonoOn.injOn ⟨mem.1.le, mem.2.le⟩ hx (hz'.trans he.symm)
    linarith

/-- The level of the crossing at the specified input or output slot. -/
def crossingHeight (k l : ℕ) (early : Bool) (i : Fin (if early then k else l)) : ℝ :=
  (existsUnique_crossingHeight k l early i).exists.choose

theorem horizontal_crossingHeight (k l : ℕ) (early : Bool) (i : Fin (if early then k else l)) :
    horizontal k l early (crossingHeight k l early i) = i.val :=
  (existsUnique_crossingHeight k l early i).exists.choose_spec

theorem horizontal_eq_iff (k l : ℕ) (early : Bool) (i : Fin (if early then k else l)) (z : ℝ) :
    horizontal k l early z = i.val ↔ z = crossingHeight k l early i :=
  ⟨fun h ↦ (existsUnique_crossingHeight k l early i).unique h (horizontal_crossingHeight ..),
    fun h ↦ h ▸ horizontal_crossingHeight ..⟩

theorem crossingHeight_strictMono (k l : ℕ) (early : Bool) : StrictMono (crossingHeight k l early) := by
  intro i j hij
  by_contra! h
  have mono := Curl.crossingTime_monotone (show
    3 * (crossingHeight k l early j - startHeight early) ≤ 3 * (crossingHeight k l early i - startHeight early)
    by linarith)
  have he := mul_le_mul_of_nonneg_left mono (show 0 ≤ span k l + 2 by linarith [span_pos k l])
  have hi := horizontal_crossingHeight k l early i
  have hj := horizontal_crossingHeight k l early j
  rw [horizontal_eq] at hi hj
  have lt : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith

private theorem crossing_argument (k l : ℕ) (early : Bool) (i : Fin (if early then k else l)) :
    3 * (crossingHeight k l early i - startHeight early) ∈ Ioo (1/4 : ℝ) (3/4) := by
  have hi := horizontal_crossingHeight k l early i
  rw [horizontal_eq] at hi
  have nonneg := Nat.cast_nonneg (α := ℝ) i.val
  have le : i.val ≤ k+l := by exact i.isLt.le.trans (by split <;> omega)
  have bound : (i.val : ℝ) ≤ (k : ℝ) + l := by exact_mod_cast le
  set x := 3 * (crossingHeight k l early i - startHeight early)
  constructor
  · by_contra! hx
    rw [crossingTime_bottom hx, mul_zero, add_zero] at hi
    linarith
  · by_contra! hx
    rw [crossingTime_top hx, mul_one] at hi
    linarith [show span k l = (k:ℝ) + l + 2 from rfl]

/-- Every crossing occurs strictly inside the traverse, at the specified depth
and with strictly positive horizontal slope relative to the stationary strand. -/
theorem crossingHeight_geometry (k l : ℕ) (early : Bool) (i : Fin (if early then k else l)) (sign : CrossingSign) :
    let z := crossingHeight k l early i
    z ∈ (if early then Ioo (1/12 : ℝ) (1/4) else Ioo (3/4) (11/12)) ∧
      depth sign z = lane sign ∧ 0 < deriv (horizontal k l early) z := by
  let z := crossingHeight k l early i
  have hx := crossing_argument k l early i
  change 3 * (z - startHeight early) ∈ _ at hx
  have bounds : z ∈ (if early then Ioo (1/12 : ℝ) (1/4) else Ioo (3/4) (11/12)) ∧
      z ∈ Icc (1/12 : ℝ) (1-1/12) := by
    cases early <;> simp only [startHeight, Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;>
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  refine ⟨bounds.1, ?_, ?_⟩
  · change lane sign * LateralPlacement.profile (1/12) z = lane sign
    rw [LateralPlacement.profile_middle (by norm_num) bounds.2.1 bounds.2.2, mul_one]
  · let x := 3 * (z - startHeight early)
    have ht := (contDiff_crossingTime.differentiable (by decide) x).hasDerivAt
    have ha := (((hasDerivAt_id z).sub_const (startHeight early)).const_mul 3)
    have hd := (((ht.comp z ha).const_mul (span k l+2)).const_add (-2)).deriv
    rw [funext (horizontal_eq k l early)]
    change 0 < deriv _ z
    rw [show deriv (fun v ↦ -2 + (span k l + 2) * crossingTime (3 * (v - startHeight early))) z =
      (span k l + 2) * (deriv crossingTime x * (3 * 1)) from hd]
    exact mul_pos (by linarith [span_pos k l]) (mul_pos (Curl.crossingTime_deriv_pos hx) (by norm_num))

end Turaev94.RibbonGraphs.CouponSlide
