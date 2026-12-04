/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.PlacementIsotopy
public import Turaev94.RibbonGraphs.RealizationProofs.Coupon
public import Turaev94.RibbonGraphs.RealizationProofs.OrientedTransport
import Mathlib.Tactic.FunProp

/-!
# Sliding a strand past a flat coupon in either depth direction

In a local box, the moving band goes from the left of the entire coupon to
its right. Its traverse takes place below or above the coupon. During the
slide its depth is constant on the swept region. A shear linear in depth
interpolates its two paths while fixing the entire planar coupon diagram.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set CategoryTheory ElementaryCoupon LateralPlacement
open scoped ContDiff

noncomputable section

/-- The front or rear depth of the passing strand, in the coupon's coordinates. -/
def lane : CrossingSign → ℝ
  | .pos => -1
  | .neg => 1

theorem lane_sq (sign : CrossingSign) : lane sign * lane sign = 1 := by cases sign <;> norm_num [lane]

/-- Motion between the two local sides, made either in the bottom or the top third. -/
def traverse (early : Bool) (z : ℝ) : ℝ :=
  if early then crossingTime (3*z) else crossingTime (3*z-2)

/-- Horizontal center relative to the first slot. The local endpoints clear the whole coupon. -/
def horizontal (k l : ℕ) (early : Bool) (z : ℝ) := -2 + (span k l + 2) * traverse early z

def depth (sign : CrossingSign) (z : ℝ) := lane sign * profile (1/12) z

theorem contDiff_horizontal (k l : ℕ) (early : Bool) : ContDiff ℝ ∞ (horizontal k l early) := by
  have hc := contDiff_crossingTime
  cases early <;> unfold horizontal traverse <;> simp only [↓reduceIte,Bool.false_eq_true] <;> fun_prop

theorem contDiff_depth (sign : CrossingSign) : ContDiff ℝ ∞ (depth sign) := by
  unfold depth profile
  fun_prop

/-- The full oriented band, including its width direction. -/
def band (k l : ℕ) (early : Bool) (sign : CrossingSign) (dir : Base) : Band :=
  shiftedBand (0 : Fin 1) dir _ _ (contDiff_horizontal k l early) (contDiff_depth sign)

/-- The two paths agree near both faces of the local box. -/
theorem horizontal_collar (k l : ℕ) {z : ℝ} (hz : z ≤ 1/12 ∨ 1-1/12 ≤ z) :
    horizontal k l false z = horizontal k l true z := by
  rcases hz with h | h
  · simp [horizontal,traverse,crossingTime_bottom (show 3*z ≤ 1/4 by linarith),
      crossingTime_bottom (show 3*z-2 ≤ 1/4 by linarith)]
  · simp [horizontal,traverse,crossingTime_top (show 3/4 ≤ 3*z by linarith),
      crossingTime_top (show 3/4 ≤ 3*z-2 by linarith)]

/-- The horizontal shear takes its prescribed value at the chosen strand depth. -/
def velocity (k l : ℕ) (sign : CrossingSign) (p : ℝ × ℝ) :=
  (horizontal k l false p.2 - horizontal k l true p.2) * (lane sign * p.1)

theorem contDiff_velocity (k l : ℕ) (sign : CrossingSign) : ContDiff ℝ ∞ (velocity k l sign) :=
  (((contDiff_horizontal k l false).comp contDiff_snd).sub
    ((contDiff_horizontal k l true).comp contDiff_snd)).mul (contDiff_const.mul contDiff_fst)

theorem velocity_collar (k l : ℕ) (sign : CrossingSign) (y : ℝ) {z : ℝ}
    (hz : z ≤ 1/12 ∨ 1-1/12 ≤ z) : velocity k l sign (y,z) = 0 := by
  simp [velocity,horizontal_collar k l hz]

/-- Smooth relative ambient isotopy implementing the local coupon slide. -/
def isotopy (k l : ℕ) (sign : CrossingSign) : AmbientIsotopy :=
  shearIsotopy 0 (velocity k l sign) contDiff_const (contDiff_velocity k l sign)
    (fun y ↦ velocity_collar k l sign y (.inl (by norm_num)))
    (fun y ↦ velocity_collar k l sign y (.inr (by norm_num)))

theorem forward_apply (k l : ℕ) (sign : CrossingSign) (τ : ℝ) (p : Space) :
    (isotopy k l sign).forward (τ,p) = (p.1 + τ * velocity k l sign p.2,p.2) := by
  simp [isotopy,shearIsotopy,depthShift,across]

theorem forward_plane (k l : ℕ) (sign : CrossingSign) (τ : ℝ) {p : Space} (hp : p.2.1 = 0) :
    (isotopy k l sign).forward (τ,p) = p := by rw [forward_apply]; simp [velocity,hp]

theorem velocity_at_band (k l : ℕ) (sign : CrossingSign) (z : ℝ) :
    velocity k l sign (depth sign z,z) = horizontal k l false z - horizontal k l true z := by
  by_cases hz : z ≤ 1/12 ∨ 1-1/12 ≤ z
  · rw [velocity_collar k l sign _ hz,horizontal_collar k l hz,sub_self]
  · push Not at hz
    simp only [velocity,depth,profile_middle (by norm_num : (0:ℝ) < 1/12) hz.1.le hz.2.le,
      mul_one,lane_sq]

/-- The endpoint carries the parametrized band for the lower crossing to the one for the upper crossing. -/
theorem endpoint_band (k l : ℕ) (sign : CrossingSign) (dir : Base) (p : ℝ × ℝ) :
    (isotopy k l sign).endpoint ((band k l true sign dir).param p) =
      (band k l false sign dir).param p := by
  obtain ⟨u,z⟩ := p
  change (isotopy k l sign).forward (1,shiftedParam _ _ _ (u,z)) = shiftedParam _ _ _ (u,z)
  rw [forward_apply,shiftedParam_apply,shiftedParam_apply]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [velocity_at_band]
  ring

theorem image_oriented_band (k l : ℕ) (sign : CrossingSign) (dir : Base) :
    (isotopy k l sign).tangentEndpoint '' (band k l true sign dir).orientedSupport =
      (band k l false sign dir).orientedSupport :=
  (isotopy k l sign).image_orientedSupport
    (fun _ hp ↦ ((mem_shiftedBand_iff ..).mp hp).2) (fun p _ ↦ endpoint_band k l sign dir p)

/-- At coupon levels the initial path is entirely on the right and the final path
is entirely on the left, with the specified overpass or underpass depth. -/
theorem band_at_coupon (k l : ℕ) (sign : CrossingSign) (dir : Base) (u z : ℝ)
    (hu : u ∈ Icc 0 1) (hz : z ∈ Icc (1/3 : ℝ) (2/3)) :
    span k l < ((band k l true sign dir).param (u,z)).1 ∧
      ((band k l false sign dir).param (u,z)).1 < 0 ∧ depth sign z = lane sign := by
  change span k l < (shiftedParam (0 : Fin 1) _ _ (u,z)).1 ∧
    (shiftedParam (0 : Fin 1) _ _ (u,z)).1 < 0 ∧ _
  have hw : profile (1/12) z = 1 := profile_middle (by norm_num) (by linarith [hz.1]) (by linarith [hz.2])
  simp only [shiftedParam_apply,horizontal,traverse,Bool.false_eq_true,↓reduceIte,
    crossingTime_top (show 3/4 ≤ 3*z by linarith [hz.1]),
    crossingTime_bottom (show 3*z-2 ≤ 1/4 by linarith [hz.2]),depth,
    hw,
    mul_one,mul_zero,Fin.val_zero,Nat.cast_zero,and_true]
  constructor <;> linarith [hu.1,hu.2]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t)

/-- Every labeled component of the elementary coupon packet is fixed throughout the slide. -/
theorem fixed_coupon_diagram (sign : CrossingSign) (τ : ℝ) {p : Space}
    (hp : p ∈ (coloredSurface s t f).surface.support) :
    (isotopy s.length t.length sign).forward (τ,p) = p :=
  forward_plane _ _ sign τ (depth_zero f p hp)

private theorem packet_range {p : Space} (hp : p ∈ (coloredSurface s t f).surface.support) :
    p.1 ∈ Icc 0 (span s.length t.length) := by
  obtain ⟨j,hj⟩ | hq := (mem_pieces_iff (strandStart ∘ labels s t) p).mp hp
  · cases j with
    | inl i =>
      have hx := ((box_support i .bottom p).mp hj).1.1
      exact ⟨by linarith [hx.1,Nat.cast_nonneg (α := ℝ) i.val],
        hx.2.trans (slot_lt_span s.length t.length .bottom i).le⟩
    | inr i =>
      have hx := ((box_support i .top p).mp hj).1.1
      exact ⟨by linarith [hx.1,Nat.cast_nonneg (α := ℝ) i.val],
        hx.2.trans (slot_lt_span s.length t.length .top i).le⟩
  · exact ((mem_couponBox _ _ p).mp hq).1

/-- The moving band stays disjoint from all the coupon's pieces for the entire motion. -/
theorem disjoint_during_slide (sign : CrossingSign) (dir : Base) (τ : ℝ) :
    Disjoint ((fun x ↦ (isotopy s.length t.length sign).forward (τ,x)) ''
      (band s.length t.length true sign dir).support) (coloredSurface s t f).surface.support := by
  rw [disjoint_left]
  rintro _ ⟨_,⟨⟨u,z⟩,hu,rfl⟩,rfl⟩ hp
  have hy := depth_zero f _ hp
  have hx := packet_range f hp
  change _ ∈ unitSquare at hu
  dsimp only at hx hy
  rw [forward_apply] at hx hy
  change (shiftedParam _ _ _ (u,z)).2.1 = 0 at hy
  rw [shiftedParam_apply] at hy
  change depth sign z = 0 at hy
  by_cases h : z ≤ 1/12 ∨ 1-1/12 ≤ z
  · change ((shiftedParam (0 : Fin 1) _ _ (u,z)).1 + τ * velocity _ _ _ (shiftedParam (0 : Fin 1) (horizontal s.length t.length true) (depth sign) (u,z)).2) ∈ _ at hx
    rw [shiftedParam_apply,velocity_collar _ _ _ _ h,mul_zero,add_zero] at hx
    rcases h with hl | hh
    · simp only [horizontal,traverse,↓reduceIte,
        crossingTime_bottom (show 3*z ≤ 1/4 by linarith),mul_zero,add_zero,
        Fin.val_zero,Nat.cast_zero,zero_add] at hx
      linarith only [hx.1,hu.1.2]
    · simp only [horizontal,traverse,↓reduceIte,
        crossingTime_top (show 3/4 ≤ 3*z by linarith),mul_one,Fin.val_zero,
        Nat.cast_zero,zero_add] at hx
      linarith only [hx.2,hu.1.1]
  · push Not at h
    rw [depth,profile_middle (by norm_num : (0:ℝ) < 1/12) h.1.le h.2.le,mul_one] at hy
    cases sign <;> norm_num [lane] at hy

end

end Turaev94.RibbonGraphs.CouponSlide
