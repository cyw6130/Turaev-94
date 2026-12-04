/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BeltBundleSlicing
public import Turaev94.RibbonGraphs.Completeness.LevelExchange

/-!
# Inserting a sliced integral belt in a larger word

The model supplies the actual ranks of its curl and crossing events. An
arbitrary prefix, suffix and horizontal context can be present in the whole
slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory StandardProjection RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- Ranks read from an assembled integral belt before its coupon turns cancel. -/
def ElementaryCoupon.IsBeltReading (n : ℤ) (f : boundaryObject s ⟶ boundaryObject t)
    (ranks : List (ℕ × WordWithBoundary C)) : Prop :=
  ∃ (A : ColoredRibbonSurface C s s) (B : ColoredRibbonSurface C t t)
    (J M : ColoredRibbonSurface C s t) (P : StandardProjection M) (m : P.SlicedProjection),
    Nonempty (StackedRepresentative (coloredSurface s t f) B J) ∧
    Nonempty (StackedRepresentative A J M) ∧ m.slices.rankedFeatures = ranks ∧
    WordEquiv false m.readWord ((fullTwistPower n s).comp
      ((ofGenerator (.coupon f)).comp (fullTwistPower (-n) t)))

/-- Every integral power admits such a ranked model for arbitrary signed bases. -/
theorem ElementaryCoupon.exists_belt_reading (n : ℤ) (f : boundaryObject s ⟶ boundaryObject t) :
    ∃ ranks, IsBeltReading n f ranks := by
  obtain ⟨A,B,J,M,P,m,S,T,read⟩ := exists_sliced_belt_stack n f
  exact ⟨_,A,B,J,M,P,m,S,T,rfl,read⟩

/-- Remove the belt at its cut in two actual larger slicings. -/
theorem StandardProjection.Slices.wordEquiv_of_integral_belt {i j i' j' p q : List (SignedColor C)}
    {G : ColoredRibbonSurface C i j} {H : ColoredRibbonSurface C i' j'}
    {D : StandardProjection G} {E : StandardProjection H} (S : Slices D p q) (T : Slices E p q)
    (n : ℤ) (f : boundaryObject s ⟶ boundaryObject t) {ranks : List (ℕ × WordWithBoundary C)}
    (model : ElementaryCoupon.IsBeltReading n f ranks) (l r : List (SignedColor C))
    (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ s) ++ r)
    (hs : S.rankedFeatures = before ++ ranks.map (fun p ↦ (l.length+p.1,p.2)) ++ after)
    (ht : T.rankedFeatures = before ++ ((ElementaryCoupon.slicing f).slices.rankedFeatures.map
      (fun p ↦ (l.length+p.1,p.2))) ++ after) : WordEquiv true S.readWord T.readWord := by
  obtain ⟨_,_,_,_,_,m,_,_,rfl,read⟩ := model
  exact S.wordEquiv_of_local_move T m.slices (ElementaryCoupon.slicing f).slices
    (read.allow_coupons.trans ((WordEquiv.coupon_belt_int n f).trans
      (ElementaryCoupon.slicing_readWord f true).symm)) l r before after cut hs ht

end Turaev94.RibbonGraphs
