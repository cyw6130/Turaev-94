/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BeltWords

/-!
# Integral powers of the coupon belt

Words compose in order of increasing height. Each application of Figure I.3.2
removes one lower turn and the opposite upper turn, including on empty bases.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- Stack an endomorphism word a prescribed number of times. -/
def RibbonWord.stackPower (w : RibbonWord s s) : ℕ → RibbonWord s s
  | 0 => .id s
  | k + 1 => w.comp (w.stackPower k)

theorem WordEquiv.stackPower_succ_right (mode : Bool) (w : RibbonWord s s) (k : ℕ) :
    WordEquiv mode (w.stackPower (k + 1)) ((w.stackPower k).comp w) := by
  induction k with
  | zero => exact (compId w).trans (idComp w).symm
  | succ k ih => exact ((refl w).comp ih).trans (assoc w (w.stackPower k) w).symm

/-- Positive integers use the right-handed generator and negative ones its inverse. -/
def RibbonWord.fullTwistPower (n : ℤ) (s : List (SignedColor C)) : RibbonWord s s :=
  match n with
  | .ofNat k => (fullTwist .pos s).stackPower k
  | .negSucc k => (fullTwist .neg s).stackPower (k + 1)

theorem WordEquiv.coupon_belt_stackPower (σ : CrossingSign) (k : ℕ)
    (f : boundaryObject s ⟶ boundaryObject t) :
    WordEquiv true (((fullTwist σ s).stackPower k).comp
      ((ofGenerator (.coupon f)).comp ((fullTwist σ.reverse t).stackPower k)))
      (ofGenerator (.coupon f)) := by
  let a := fullTwist σ s
  let b := fullTwist σ.reverse t
  let c := ofGenerator (.coupon f)
  change WordEquiv true ((a.stackPower k).comp (c.comp (b.stackPower k))) c
  induction k with
  | zero => exact (idComp _).trans (compId c)
  | succ k ih =>
    apply ((refl _).comp ((refl c).comp (stackPower_succ_right true b k))).trans
    apply (assoc a (a.stackPower k) _).trans
    apply ((refl a).comp ((refl _).comp (assoc c _ b).symm)).trans
    apply ((refl a).comp (assoc (a.stackPower k) _ b).symm).trans
    exact ((refl a).comp (ih.comp (refl b))).trans (coupon_belt σ f)

/-- Cancel any integral winding with its inverse across the coupon. -/
theorem WordEquiv.coupon_belt_int (n : ℤ) (f : boundaryObject s ⟶ boundaryObject t) :
    WordEquiv true ((fullTwistPower n s).comp ((ofGenerator (.coupon f)).comp
      (fullTwistPower (-n) t))) (ofGenerator (.coupon f)) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact coupon_belt_stackPower .pos 0 f
    | succ k => exact coupon_belt_stackPower .pos (k+1) f
  | negSucc k => exact coupon_belt_stackPower .neg (k+1) f

end Turaev94
