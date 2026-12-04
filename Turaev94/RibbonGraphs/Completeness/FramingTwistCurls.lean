/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.OppositeCurls
public import Turaev94.RibbonGraphs.Completeness.BeltBundleWords
import Turaev94.RibbonGraphs.ProjectionProofs.CouponFree

/-!
# The framing contribution of curls

The signed sum of crossings and twists is invariant under the tangle
relations. It distinguishes a single framed turn from a vertical band.
A helicoid can be represented by a curl of the same sign, and an opposite
pair gives the framed move of I.4.7.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonWord RibbonGraphs SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

private def signedCount : {s t : List (SignedColor C)} → RibbonWord s t → ℤ
  | _, _, .id _ => 0
  | _, _, .ofGenerator (.x σ _ _) | _, _, .ofGenerator (.z σ _ _)
  | _, _, .ofGenerator (.twist σ _) => Curl.turns σ
  | _, _, .ofGenerator (.cup _) | _, _, .ofGenerator (.cap _)
  | _, _, .ofGenerator (.coupon _) => 0
  | _, _, .comp f g | _, _, .tensor f g => signedCount f + signedCount g

private theorem signedCount_cast {s' t' : List (SignedColor C)} (h : s = s') (k : t = t')
    (w : RibbonWord s t) : signedCount (w.castBoundary h k) = signedCount w := by
  cases h
  cases k
  rfl

private theorem signedCount_fundamental {f g : RibbonWord s t} (h : FundamentalRelation f g) :
    signedCount f = signedCount g := by
  cases h <;> first | rfl | (rename_i σ _ _; cases σ <;> rfl)

private theorem signedCount_invariant {f g : RibbonWord s t} (h : WordEquiv false f g) :
    signedCount f = signedCount g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | comp _ _ ih jh | tensor _ _ ih jh => exact congrArg₂ (· + ·) ih jh
  | idComp | tensorUnitLeft => exact zero_add _
  | compId => exact add_zero _
  | assoc => exact add_assoc ..
  | tensorId => rfl
  | interchange => exact add_add_add_comm ..
  | tensorAssoc => rw [signedCount_cast]; exact add_assoc ..
  | tensorUnitRight => rw [signedCount_cast]; exact add_zero _
  | tangle h => exact signedCount_fundamental h
  | coupon h _ => contradiction

/-- Exactly zero repetitions of a same-sign framing curl can be erased on
a single downward band, even with the coupon relations enabled. -/
theorem WordEquiv.twist_stackPower_id_iff (mode : Bool) (σ : CrossingSign) (k : ℕ) (V : C) :
    WordEquiv mode ((twist σ V).stackPower k) (.id [down V]) ↔ k = 0 := by
  have count (j : ℕ) : signedCount ((twist σ V).stackPower j) = (j : ℤ) * Curl.turns σ := by
    induction j with
    | zero => exact (zero_mul _).symm
    | succ j ih =>
      change Curl.turns σ + signedCount ((twist σ V).stackPower j) = _
      rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm]
  constructor
  · intro h
    have free (j : ℕ) : ((twist σ V).stackPower j).CouponFree := by
      induction j with
      | zero => trivial
      | succ _ ih => exact ⟨trivial, ih⟩
    have eq := signedCount_invariant (h.of_couponFree (c := false) (free k))
    change signedCount ((twist σ V).stackPower k) = 0 at eq
    rw [count] at eq
    exact_mod_cast (mul_eq_zero.mp eq).resolve_right (by cases σ <;> decide)
  · rintro rfl
    exact .refl _

/-- A sliced representative of the one-turn helicoid distinguishes it from the
identity word. Stacking its curl with any opposite drawing reads the identity. -/
theorem RibbonGraphs.Curl.Drawing.exists_sliced_framing_turn {σ : CrossingSign}
    (A : Curl.Drawing σ) (B : Curl.Drawing σ.reverse) (V : C) :
    ∃ (a : (A.projection V).SlicedProjection)
      (K : ColoredRibbonSurface C [down V] [down V]) (D : StandardProjection K)
      (d : D.SlicedProjection),
      a.realization = (Twist.coloredTangle (Curl.turns σ) (down V)).val.isotopyClass ∧
      WordEquiv false a.readWord (twist σ V) ∧
      ¬ WordEquiv true a.readWord (.id [down V]) ∧
      Nonempty (StackedRepresentative (A.tangle V).val (B.tangle V).val K) ∧
      d.realization = (verticalTangle [down V]).val.isotopyClass ∧
      WordEquiv false d.readWord (.id [down V]) := by
  obtain ⟨a, read⟩ := A.exists_slicing V
  obtain ⟨K,D,d,stacked,cls,pair⟩ := A.exists_sliced_opposite_curls B V
  refine ⟨a,K,D,d,(Curl.ambientIsotopic_coloredTangle (Curl.turns σ) A.radius
    (down V) A.blackboard).isotopyClass_eq.symm,read,?_,stacked,cls,pair⟩
  intro h
  have eq := (WordEquiv.compId (twist σ V)).trans (read.allow_coupons.symm.trans h)
  exact Nat.one_ne_zero ((WordEquiv.twist_stackPower_id_iff true σ 1 V).mp eq)

end Turaev94
