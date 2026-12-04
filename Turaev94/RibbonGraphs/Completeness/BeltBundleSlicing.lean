/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BeltBundleWords
public import Turaev94.RibbonGraphs.Completeness.BeltSlicing
public import Turaev94.RibbonGraphs.CategoryLaws.ClassTensor
import Turaev94.RibbonGraphs.RealizationProofs.SlicedTensorRealization
import Turaev94.RibbonGraphs.RealizationProofs.SlicedCompRealization

/-!
# Sliced stacks and vertical neighbors of integral coupon belts

Construct both twist blocks by stacking coupon-free representatives. The
slicing reads the expanded belt before the coupon relation is used.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory RibbonWord StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

private theorem exists_stackPower {G : ColoredRibbonSurface C s s} {D : StandardProjection G}
    (a : D.SlicedProjection) {w : RibbonWord s s} (read : WordEquiv false a.readWord w) (k : ℕ) :
    ∃ (K : ColoredRibbonSurface C s s) (P : StandardProjection K) (d : P.SlicedProjection),
      WordEquiv false d.readWord (w.stackPower k) := by
  induction k with
  | zero => exact ⟨_, _, verticalSlicing s, .refl _⟩
  | succ k ih =>
    obtain ⟨_,_,d,hd⟩ := ih
    obtain ⟨K,P,e,_,he⟩ := a.exists_sliced_stack d
    exact ⟨K,P,e,he.trans (read.comp hd)⟩

/-- Adjoin actual vertical representatives on both sides of a complete slicing. -/
theorem StandardProjection.SlicedProjection.exists_sliced_vertical_context
    {G : ColoredRibbonSurface C s t} {D : StandardProjection G} (d : D.SlicedProjection)
    (l r : List (SignedColor C)) :
    ∃ (K : ColoredRibbonSurface C ((l ++ s) ++ r) ((l ++ t) ++ r))
      (P : StandardProjection K) (e : P.SlicedProjection),
      e.realization = (((verticalTangle l).val.isotopyClass.juxtapose d.realization).juxtapose
        (verticalTangle r).val.isotopyClass) ∧
      WordEquiv false e.readWord (((RibbonWord.id l).tensor d.readWord).tensor (.id r)) := by
  obtain ⟨A,_,a,ha,ra⟩ := (verticalSlicing l).exists_sliced_juxtaposition d
  obtain ⟨K,P,e,he,re⟩ := a.exists_sliced_juxtaposition (verticalSlicing r)
  exact ⟨K,P,e,he.trans (congrArg (fun g ↦ RibbonGraphHom.juxtapose g
    (verticalTangle r).val.isotopyClass) ha),re.trans (ra.tensor (.refl _))⟩

namespace ElementaryCoupon

private theorem exists_twist_blocks (n : ℤ) (f : boundaryObject s ⟶ boundaryObject t) :
    ∃ (A : ColoredRibbonSurface C s s) (P : StandardProjection A) (a : P.SlicedProjection)
      (B : ColoredRibbonSurface C t t) (Q : StandardProjection B) (b : Q.SlicedProjection),
      WordEquiv false a.readWord (fullTwistPower n s) ∧
      WordEquiv false b.readWord (fullTwistPower (-n) t) := by
  let admits {u : List (SignedColor C)} (w : RibbonWord u u) :=
    ∃ (G : ColoredRibbonSurface C u u) (D : StandardProjection G) (d : D.SlicedProjection),
      WordEquiv false d.readWord w
  have blocks (σ : CrossingSign) (k : ℕ) :
      admits ((fullTwist σ s).stackPower k) ∧ admits ((fullTwist σ.reverse t).stackPower k) := by
    obtain ⟨_,_,_,_,a,b,_,_,_,_,ha,hb,_⟩ := exists_sliced_belt_of_fullTwists σ f
    exact And.intro (exists_stackPower a ha k) (exists_stackPower b hb k)
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact ⟨_,_,verticalSlicing s,_,_,verticalSlicing t,.refl _,.refl _⟩
    | succ k =>
      obtain ⟨⟨A,P,a,ha⟩,⟨B,Q,b,hb⟩⟩ := blocks .pos (k+1)
      exact ⟨A,P,a,B,Q,b,ha,hb⟩
  | negSucc k =>
    obtain ⟨⟨A,P,a,ha⟩,⟨B,Q,b,hb⟩⟩ := blocks .neg (k+1)
    exact ⟨A,P,a,B,Q,b,ha,hb⟩

/-- The actual unpadded belt stack, with its two gluing witnesses and the
expanded read word before applying any coupon relation. -/
theorem exists_sliced_belt_stack (n : ℤ) (f : boundaryObject s ⟶ boundaryObject t) :
    ∃ (A : ColoredRibbonSurface C s s) (B : ColoredRibbonSurface C t t)
      (J M : ColoredRibbonSurface C s t) (P : StandardProjection M) (m : P.SlicedProjection),
      Nonempty (StackedRepresentative (coloredSurface s t f) B J) ∧
      Nonempty (StackedRepresentative A J M) ∧
      WordEquiv false m.readWord ((fullTwistPower n s).comp
        ((ofGenerator (.coupon f)).comp (fullTwistPower (-n) t))) := by
  obtain ⟨A,_,a,B,_,b,ha,hb⟩ := exists_twist_blocks n f
  obtain ⟨J,_,j,S,hj⟩ := (slicing f).exists_sliced_stack b
  obtain ⟨M,_,m,T,hm⟩ := a.exists_sliced_stack j
  exact ⟨A,B,J,M,_,m,S,T,hm.trans (ha.comp (hj.trans ((slicing_readWord f false).comp hb)))⟩

/-- Stack lower turns, the labeled coupon, and upper turns. The first reading
uses tangle relations alone. The second cancels the turns across the coupon. -/
theorem exists_sliced_padded_belt_stack (n : ℤ) (f : boundaryObject s ⟶ boundaryObject t)
    (l r : List (SignedColor C)) :
    ∃ (A : ColoredRibbonSurface C s s) (B : ColoredRibbonSurface C t t)
      (J M : ColoredRibbonSurface C s t)
      (K : ColoredRibbonSurface C ((l ++ s) ++ r) ((l ++ t) ++ r))
      (P : StandardProjection K) (d : P.SlicedProjection),
      Nonempty (StackedRepresentative (coloredSurface s t f) B J) ∧
      Nonempty (StackedRepresentative A J M) ∧
      d.realization = (((verticalTangle l).val.isotopyClass.juxtapose M.isotopyClass).juxtapose
        (verticalTangle r).val.isotopyClass) ∧
      WordEquiv false d.readWord (((RibbonWord.id l).tensor ((fullTwistPower n s).comp
        ((ofGenerator (.coupon f)).comp (fullTwistPower (-n) t)))).tensor (.id r)) ∧
      WordEquiv true d.readWord (((RibbonWord.id l).tensor (ofGenerator (.coupon f))).tensor (.id r)) := by
  obtain ⟨A,B,J,M,_,m,S,T,core⟩ := exists_sliced_belt_stack n f
  obtain ⟨K,P,d,eq,hd⟩ := m.exists_sliced_vertical_context l r
  have read := hd.trans (((WordEquiv.refl _).tensor core).tensor (.refl _))
  exact ⟨A,B,J,M,K,P,d,S,T,eq,read,read.allow_coupons.trans
    (((WordEquiv.refl _).tensor (WordEquiv.coupon_belt_int n f)).tensor (.refl _))⟩

end ElementaryCoupon

end Turaev94.RibbonGraphs
