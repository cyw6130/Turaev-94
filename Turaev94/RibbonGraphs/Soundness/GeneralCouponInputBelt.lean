/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeneralCouponStack
public import Turaev94.RibbonGraphs.Soundness.GeneralCoupon

/-!
# A belt at a coupon with one downward input and no outputs

Rotate the input band through a full turn in the lower half of the stack.
The endpoint is stationary on the upper graph. The return rotation takes
place above the top of the coupon, where there are no output bands.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponBelt

open Set CategoryTheory MonoidalCategory Twist ElementaryCoupon SignedColor RibbonWord
open scoped ContDiff

noncomputable section

def inputAngle (n : ℤ) (z : ℝ) := angle n (2*z) + angle (-n) (8*z-7)

theorem inputAngle_collar (n : ℤ) {z : ℝ} (h : z ≤ 1/32 ∨ 1-1/32 ≤ z) :
    inputAngle n z = 0 := by
  rcases h with h|h
  · simp only [inputAngle,angle,crossingTime_bottom (by linarith : 2*z ≤ 1/4),
      crossingTime_bottom (by linarith : 8*z-7 ≤ 1/4),mul_zero,add_zero]
  · simp only [inputAngle,angle,crossingTime_top (by linarith : 3/4 ≤ 2*z),
      crossingTime_top (by linarith : 3/4 ≤ 8*z-7),mul_one,Int.cast_neg,neg_mul,add_neg_cancel]

def inputIsotopy (n : ℤ) : AmbientIsotopy := rotationIsotopy (inputAngle n)
  (((smooth_angle n).comp (contDiff_const.mul contDiff_id)).add
    ((smooth_angle (-n)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  (inputAngle_collar _ (.inl (by norm_num))) (inputAngle_collar _ (.inr (by norm_num)))

theorem inputIsotopy_endpoint (n : ℤ) (p : Space) :
    (inputIsotopy n).endpoint p = rotate (inputAngle n p.2.2) p := by
  change rotate (1 * inputAngle n p.2.2) p = _
  rw [one_mul]

theorem inputIsotopy_collared (n : ℤ) : (inputIsotopy n).Collared :=
  ⟨1/32,by norm_num,fun p hp ↦ by
    rw [inputIsotopy_endpoint,inputAngle_collar _ (hp.imp LT.lt.le LT.lt.le),rotate_zero]⟩

theorem inputIsotopy_lower (n : ℤ) (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    (inputIsotopy n).endpoint (compressHeight 0 (rectangleParam (0 : Fin 1) p)) =
      compressHeight 0 (Twist.param n p) := by
  obtain ⟨u,z⟩ := p
  have h : inputAngle n (z/2) = angle n z := by
    have hz : angle (-n) (8*(z/2)-7) = 0 := by
      rw [angle,crossingTime_bottom (by linarith [hp.2.2]),mul_zero]
    rw [inputAngle,show 2*(z/2) = z by ring,hz,add_zero]
  rw [inputIsotopy_endpoint,rectangleParam_apply]
  simp only [compressHeight,zero_add,h,rotate,Twist.param,radius,sine,cosine,Fin.val_zero,Nat.cast_zero,
    zero_mul,sub_zero,add_zero]
  congr 2 <;> ring

theorem inputIsotopy_fixed_above (n : ℤ) {p : Space} (hp : p.2.2 ∈ Icc 0 (2/3 : ℝ)) :
    (inputIsotopy n).endpoint (compressHeight (1/2) p) = compressHeight (1/2) p := by
  have h : inputAngle n (1/2+p.2.2/2) = n*(2*Real.pi) := by
    simp only [inputAngle,angle,crossingTime_top (by linarith [hp.1] : 3/4 ≤ 2*(1/2+p.2.2/2)),
      crossingTime_bottom (by linarith [hp.2] : 8*(1/2+p.2.2/2)-7 ≤ 1/4),mul_zero,mul_one,add_zero]
  rw [inputIsotopy_endpoint]
  change rotate (inputAngle n (1/2+p.2.2/2)) _ = _
  rw [h]
  simpa only [zero_add,rotate_zero] using rotate_add_turns 0 n (compressHeight (1/2) p)

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

private theorem no_output_height {s : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject [])
    {p : Space} (hp : p ∈ (coloredSurface s [] f).surface.support) : p.2.2 ∈ Icc (0:ℝ) (2/3) := by
  rcases (mem_pieces_iff (strandStart ∘ labels s []) p).mp hp with ⟨i|i,h⟩|h
  · have hz := ((box_support i .bottom p).mp h).2
    exact ⟨hz.1,hz.2.trans (by norm_num [bandBox])⟩
  · exact i.elim0
  · have hz := ((mem_couponBox s.length 0 p).mp h).2.2
    exact ⟨(by linarith [hz.1]),hz.2⟩

/-- A rigid turn of the entire input block can be absorbed by a coupon without outputs,
with all input intervals and their signed colors retained. -/
theorem bundle_comp_coupon (M : RibbonGraphCategoryData C) (n : ℤ) {s : List (SignedColor C)}
    (f : boundaryObject s ⟶ boundaryObject []) :
    letI := M.category
    cast (M.same s s).symm (bundle n s).val.isotopyClass ≫ M.evalInGeom (.ofGenerator (.coupon f)) =
      M.evalInGeom (.ofGenerator (.coupon f)) := by
  let := M.category
  let H := coloredSurface s [] f
  let G := (verticalTangle s).val
  obtain ⟨K,⟨S⟩⟩ := (M.stack G H).1
  have unit : cast (M.same _ _).symm K.isotopyClass = M.evalInGeom (.ofGenerator (.coupon f)) := by
    have h := (M.stack G H).2 K ⟨S⟩
    rw [show cast (M.same _ _).symm G.isotopyClass = 𝟙 _ from M.vertical _] at h
    exact h.trans (@Category.id_comp (RibbonGraphCat C) M.category _ _ _)
  let I := inputIsotopy n
  have hi := inputIsotopy_collared n
  have chart (i : Fin s.length) (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
      I.endpoint (compressHeight 0 (rectangleParam i p)) = compressHeight 0 (((bundle n s).val.surface.band i).param p) := by
    obtain ⟨u,z⟩ := p
    have halfAngle : inputAngle n (z/2) = angle n z := by
      have hz : angle (-n) (8*(z/2)-7) = 0 := by
        rw [angle,crossingTime_bottom (by linarith [hp.2.2]),mul_zero]
      rw [inputAngle,show 2*(z/2) = z by ring,hz,add_zero]
    rw [inputIsotopy_endpoint,bundle_chart _ _ _ _ _ hp.2.2,rectangleParam_apply]
    simp only [compressHeight,zero_add,halfAngle,rotate]
  have stack := nonempty_stacked_inputBundle n s H K S I hi rfl chart
    (fun p hp ↦ inputIsotopy_fixed_above n (no_output_height f hp))
  exact ((M.stack (bundle n s).val H).2 _ stack).symm.trans ((congrArg (cast (M.same s []).symm)
    (I.ambientIsotopic_mapColoredSurface K hi).isotopyClass_eq.symm).trans unit)

/-- Either signed twist can be absorbed by the upper coupon. -/
theorem evalInGeom_inputTwist (M : RibbonGraphCategoryData C) (i : CrossingSign) (V : C)
    (f : boundaryObject [down V] ⟶ boundaryObject []) :
    M.evalInGeom ((twist i V).comp (.ofGenerator (.coupon f))) = M.evalInGeom (.ofGenerator (.coupon f)) := by
  let := M.category
  let n : ℤ := match i with | .pos => 1 | .neg => -1
  have g : GeometricModel (twist i V) (Twist.coloredTangle n (down V)).val := by
    cases i <;> exact .generator _
  have h := g.isotopy (ambientIsotopic_equivalence.symm (ambientIsotopic_bundle_singleton n (down V)))
  exact (congrArg (· ≫ M.evalInGeom (.ofGenerator (.coupon f))) (h.evalInGeom_eq M)).trans
    (bundle_comp_coupon M n f)

/-- The exact belt relation for a singleton downward input and empty output. -/
theorem evalInGeom_input_belt (M : RibbonGraphCategoryData C) (V : C)
    (f : boundaryObject [down V] ⟶ boundaryObject []) :
    M.evalInGeom ((fullTwist .neg [down V]).comp ((ofGenerator (.coupon f)).comp (fullTwist .pos []))) =
      M.evalInGeom (.ofGenerator (.coupon f)) := by
  let := M.category
  have h := evalInGeom_fullTwist_singleton M .neg (down V)
  change M.evalInGeom (fullTwist .neg [down V]) ≫ (M.evalInGeom (.ofGenerator (.coupon f)) ≫ 𝟙 _) = _
  rw [h]
  exact (congrArg (M.evalInGeom (strandTwist .neg (down V)) ≫ ·)
    (@Category.comp_id (RibbonGraphCat C) M.category _ _ _)).trans (evalInGeom_inputTwist M .neg V f)

end

end Turaev94.RibbonGraphs.CouponBelt
