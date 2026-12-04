/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelLevels

/-!
# Standard projections of the two coupon slide endpoints

The entire moving ribbon retains positive picture Jacobian. Its only
projected double points are transverse encounters with the active comb,
and it clears the coupon frame throughout the middle third.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set CategoryTheory StandardProjection ElementaryCoupon

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (a : SignedColor C) {s t : List (SignedColor C)} (early : Bool) (sign : CrossingSign)
variable (f : boundaryObject s ⟶ boundaryObject t)

theorem pass_tooth_transverse (i : (Slots s.length t.length early)) :
    0 < pictureArea ((coloredSurface a s t early sign f).surface.tangent (passPoint a early sign f i))
      ((coloredSurface a s t early sign f).surface.tangent (toothPoint a early sign f i i)) := by
  simp only [passPoint, toothPoint, tangent_point]
  have calcArea (v : ℝ × ℝ) (h : v = (0,1/3)) (u : ℝ) (hu : 0 < u) :
      0 < pictureArea (u,1) v := by rw [h]; simpa [pictureArea] using (div_pos hu (by norm_num : (0:ℝ)<3))
  apply calcArea _ _ _ (pass_at_level _ _ early i sign).2.2
  cases early <;> rfl

private theorem pass_fiber (i : (Slots s.length t.length early)) {p : (coloredSurface a s t early sign f).surface.CorePoint} (h : (coloredSurface a s t early sign f).surface.location p =
    (slotX early i,level _ _ early i)) :
    p = passPoint a early sign f i ∨ p = toothPoint a early sign f i i := by
  obtain hp|⟨j,rfl⟩ := fiber_at_level a early sign f i p (congrArg Prod.snd h)
  · exact .inl hp
  · rw [location_toothPoint] at h
    obtain rfl := (slotX_strictMono _ _ early).injective (congrArg Prod.fst h)
    exact .inr rfl

private theorem pass_tooth_interior (i : (Slots s.length t.length early)) :
    (coloredSurface a s t early sign f).surface.InteriorParameter (passPoint a early sign f i) ∧
      (coloredSurface a s t early sign f).surface.InteriorParameter (toothPoint a early sign f i i) := by
  have bounds := level_mem _ _ early i
  change level _ _ early i ∈ Ioo (0:ℝ) 1 ∧ 3 * level _ _ early i - (if early then 0 else 2) ∈ Ioo (0:ℝ) 1
  cases early <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
    exact ⟨⟨by linarith [bounds.1], by linarith [bounds.2]⟩,
      ⟨by linarith [bounds.1], by linarith [bounds.2]⟩⟩

theorem pass_at_coupon (k l : ℕ) (early : Bool) {z : ℝ} (hz : z ∈ Icc (1/3 : ℝ) (2/3)) :
    if early then span (k+1) l < 1 + passOffset k l early z else 1 + passOffset k l early z < 0 := by
  cases early <;> simp [passOffset, collarOffset_middle _ _ (by exact ⟨by linarith [hz.1],by linarith [hz.2]⟩ :
    z ∈ Icc (1/12:ℝ) (11/12)), horizontal, traverse,
    crossingTime_top (by linarith [hz.1] : 3/4 ≤ 3*z), crossingTime_bottom (by linarith [hz.2] : 3*z-2 ≤ 1/4)]

private theorem contact (p : (coloredSurface a s t early sign f).surface.CorePoint) (q : Fin 1) :
    (coloredSurface a s t early sign f).surface.location p ∈ (couponBox (s.length+1) t.length).frame.rectangle ↔
      (coloredSurface a s t early sign f).surface.AttachedAt p q := by
  refine Iff.trans ?_ ((coloredSurface a s t early sign f).surface.coreCurve_mem_coupon_iff p q)
  change _ ↔ _ ∈ (couponBox (s.length+1) t.length).rectangle.support
  rw [(FlatBox.frame_realizes (couponBox (s.length+1) t.length)).1]
  change _ ↔ _ ∧ _
  refine ⟨fun h ↦ ⟨h,?_⟩,And.left⟩
  obtain ⟨j,u,rfl⟩ := exists_point a early sign f p
  change (coloredSurface a s t early sign f).surface.depthCoord _ = (0 : ℝ)
  rw [depth_point]
  rcases j with _ | (i|j)
  · rw [location_point] at h
    change (1+passOffset s.length t.length early u.val) ∈ Icc 0 (span (s.length+1) t.length) ∧
      u.val ∈ Icc (1/3:ℝ) (2/3) at h
    have outside := pass_at_coupon s.length t.length early h.2
    cases early
    · exact (h.1.1.not_gt outside).elim
    · exact (h.1.2.not_gt outside).elim
  · rfl
  · rfl

/-- The actual standard projection on the selected side of the slide. -/
def projection : StandardProjection (coloredSurface a s t early sign f) where
  frame _ := (couponBox (s.length+1) t.length).frame
  flat _ := FlatBox.frame_realizes _
  disjoint_frames _ _ h := (h (Subsingleton.elim (α := Fin 1) _ _)).elim
  band_blackboard b := by
    change (chart early sign _ (bandIndex _ _ b)).IsBlackboard
    cases bandIndex s.length t.length b with
    | some j => exact FlatBox.isBlackboard _
    | none =>
      intro p _
      change 0 < pictureArea (picture (fderiv ℝ (shiftedParam _ _ _) p (1,0)))
        (picture (fderiv ℝ (shiftedParam _ _ _) p (0,1)))
      rw [shiftedParam_fderiv _ (contDiff_passOffset ..) (contDiff_depth sign)]
      norm_num [pictureArea,picture,verticalLinear,shiftLinear]
  annulus_blackboard j := j.elim0
  coupon_blackboard _ := FlatBox.isBlackboard _
  regular p ne := (tangent_height_pos a early sign f p).ne' (congrArg Prod.snd ne)
  separated_depth p q ne he := by
    have h := crossing_cases a early sign f ne he
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;> rw [depth_passPoint,depth_toothPoint] <;> cases sign <;> norm_num [lane]
  double_points p q r hp hr := by
    have ne : p ≠ q := fun eq ↦ hp.2.ne (congrArg (coloredSurface a s t early sign f).surface.depthCoord eq)
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := crossing_cases a early sign f ne hp.1
    · exact pass_fiber a early sign f i (hr.trans (location_passPoint ..))
    · exact (pass_fiber a early sign f i (hr.trans (location_toothPoint ..))).symm
  transverse p q hp := by
    have ne : p ≠ q := fun eq ↦ hp.2.ne (congrArg (coloredSurface a s t early sign f).surface.depthCoord eq)
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := crossing_cases a early sign f ne hp.1
    · exact (pass_tooth_transverse a early sign f i).ne'
    · have h := pass_tooth_transverse a early sign f i
      unfold pictureArea at h ⊢
      linarith only [h]
  interior_crossings p q hp := by
    have ne : p ≠ q := fun eq ↦ hp.2.ne (congrArg (coloredSurface a s t early sign f).surface.depthCoord eq)
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := crossing_cases a early sign f ne hp.1
    · exact pass_tooth_interior a early sign f i
    · exact (pass_tooth_interior a early sign f i).symm
  coupon_contacts p q := by exact contact a early sign f p q

end Turaev94.RibbonGraphs.CouponSlide
