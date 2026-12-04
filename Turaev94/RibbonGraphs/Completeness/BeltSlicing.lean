/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BeltWords
public import Turaev94.RibbonGraphs.RealizationProofs.CurlSlicing
public import Turaev94.RibbonGraphs.RealizationProofs.Coupon
import Turaev94.RibbonGraphs.RealizationProofs.WordRealize

/-!
# Slicing a coupon between two full twists

Stacking the two sliced twist blocks against the elementary coupon realizes the
belt word. For one downward band on each base the blocks can be the actual
three-event curl drawings, with arbitrary choices of their admissible radii.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.ElementaryCoupon

open CategoryTheory SignedColor StandardProjection RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- The slicing of the assembled belt is equivalent to the elementary coupon
for both winding signs. Both witnesses of geometric stacking are retained. -/
theorem exists_sliced_belt (σ : CrossingSign) (f : boundaryObject s ⟶ boundaryObject t)
    {G : ColoredRibbonSurface C s s} {P : StandardProjection G} (a : P.SlicedProjection)
    {H : ColoredRibbonSurface C t t} {Q : StandardProjection H} (b : Q.SlicedProjection)
    (lower : WordEquiv false a.readWord (fullTwist σ s))
    (upper : WordEquiv false b.readWord (fullTwist σ.reverse t)) :
    ∃ (J : ColoredRibbonSurface C s t) (K : ColoredRibbonSurface C s t)
      (D : StandardProjection K) (d : D.SlicedProjection),
      Nonempty (StackedRepresentative (coloredSurface s t f) H J) ∧
      Nonempty (StackedRepresentative G J K) ∧ WordEquiv true d.readWord (slicing f).readWord := by
  obtain ⟨J,_,j,S,hj⟩ := (slicing f).exists_sliced_stack b
  obtain ⟨K,D,d,T,hd⟩ := a.exists_sliced_stack j
  have right := hj.trans ((slicing_readWord f false).comp upper)
  exact ⟨J,K,D,d,S,T,(hd.trans (lower.comp right)).allow_coupons.trans
    ((WordEquiv.coupon_belt σ f).trans (slicing_readWord f true).symm)⟩

private theorem couponFree_fullTwist (σ : CrossingSign) (u : List (SignedColor C)) :
    (fullTwist σ u).CouponFree := by
  have pass (a : SignedColor C) (r : List (SignedColor C)) :
      (crossRight σ a r).CouponFree ∧ (crossLeft σ a r).CouponFree := by
    induction r with
    | nil => exact ⟨trivial,trivial⟩
    | cons b r ih =>
      exact ⟨⟨⟨couponFree_crossing ..,trivial⟩,trivial,ih.1⟩,⟨⟨trivial,ih.2⟩,couponFree_crossing ..,trivial⟩⟩
  induction u with
  | nil => trivial
  | cons a r ih =>
    have ht : (strandTwist σ a).CouponFree := by cases a <;> simp [strandTwist, CouponFree]
    exact ⟨⟨ht,ih⟩,pass a r⟩

/-- For an arbitrary signed arity, the two full twists have coupon-free
geometric representatives on either side of a single elementary coupon. -/
theorem exists_sliced_belt_of_fullTwists (σ : CrossingSign) (f : boundaryObject s ⟶ boundaryObject t) :
    ∃ (G : ColoredRibbonTangle C s s) (H : ColoredRibbonTangle C t t)
      (P : StandardProjection G.val) (Q : StandardProjection H.val) (a : P.SlicedProjection) (b : Q.SlicedProjection)
      (J K : ColoredRibbonSurface C s t) (D : StandardProjection K) (d : D.SlicedProjection),
      WordEquiv false a.readWord (fullTwist σ s) ∧ WordEquiv false b.readWord (fullTwist σ.reverse t) ∧
      Nonempty (StackedRepresentative (coloredSurface s t f) H.val J) ∧
      Nonempty (StackedRepresentative G.val J K) ∧ WordEquiv true d.readWord (slicing f).readWord := by
  obtain ⟨_,G,P,a,_,ha⟩ := (fullTwist σ s).exists_realizesTangle (couponFree_fullTwist σ s)
  obtain ⟨_,H,Q,b,_,hb⟩ := (fullTwist σ.reverse t).exists_realizesTangle (couponFree_fullTwist σ.reverse t)
  obtain ⟨J,K,D,d,witness⟩ := exists_sliced_belt σ f a b ha hb
  exact ⟨G,H,P,Q,a,b,J,K,D,d,ha,hb,witness⟩

private theorem fullTwist_singleton_down (σ : CrossingSign) (V : C) :
    WordEquiv false (fullTwist σ [down V]) (twist σ V) := by
  apply (WordEquiv.comp (.tensorUnitRight _) (.idComp _)).trans
  exact .compId _

/-- One downward input and one downward output suffice for a belt assembled
entirely from the two explicit curled strips and the single coupon slice. -/
theorem exists_sliced_curl_belt {σ : CrossingSign} (A : Curl.Drawing σ) (B : Curl.Drawing σ.reverse)
    {V W : C} (f : boundaryObject [down V] ⟶ boundaryObject [down W]) :
    ∃ (J K : ColoredRibbonSurface C [down V] [down W]) (D : StandardProjection K) (d : D.SlicedProjection),
      Nonempty (StackedRepresentative (coloredSurface [down V] [down W] f) (B.tangle W).val J) ∧
      Nonempty (StackedRepresentative (A.tangle V).val J K) ∧ WordEquiv true d.readWord (slicing f).readWord := by
  obtain ⟨a,ha⟩ := A.exists_slicing V
  obtain ⟨b,hb⟩ := B.exists_slicing W
  exact exists_sliced_belt σ f a b (ha.trans (fullTwist_singleton_down σ V).symm)
    (hb.trans (fullTwist_singleton_down σ.reverse W).symm)

end Turaev94.RibbonGraphs.ElementaryCoupon
