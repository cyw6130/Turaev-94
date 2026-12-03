/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainEnds
public import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Boundary and coupon ports of a stack

Every surviving port names its original band and parameter base. Lower
outputs and upper inputs are exactly the ends removed by gluing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StackPorts

open CategoryTheory MonoidalCategory LateralPlacement
noncomputable section
variable (G : RibbonSurface k l) (H : RibbonSurface l m)

abbrev Target := Port k m (G.coupons+H.coupons) (combinedArity G H)
abbrev Original := Port k l G.coupons G.arity ⊕ Port l m H.coupons H.arity

def original : Target G H → Original G H
  | .input i => .inl (.input i)
  | .output i => .inr (.output i)
  | .coupon q a i => Fin.addCases (motive := fun q ↦ Fin (combinedArity G H q a) → _)
      (fun q j ↦ .inl (.coupon q a (Fin.cast (by simp [combinedArity]) j)))
      (fun q j ↦ .inr (.coupon q a (Fin.cast (by simp [combinedArity]) j))) q i

def lowerCoupon (q : Fin G.coupons) (a : Base) (i : Fin (G.arity q a)) : Target G H :=
  .coupon (q.castAdd H.coupons) a (Fin.cast (by simp [combinedArity]) i)

def upperCoupon (q : Fin H.coupons) (a : Base) (i : Fin (H.arity q a)) : Target G H :=
  .coupon (Fin.natAdd G.coupons q) a (Fin.cast (by simp [combinedArity]) i)

@[simp] theorem original_lowerCoupon (q a i) :
    original G H (lowerCoupon G H q a i) = .inl (.coupon q a i) := by simp [original,lowerCoupon]
@[simp] theorem original_upperCoupon (q a i) :
    original G H (upperCoupon G H q a i) = .inr (.coupon q a i) := by simp [original,upperCoupon]

def restrictPort : Original G H → Option (Target G H)
  | .inl (.input i) => some (.input i)
  | .inl (.output _) => none
  | .inr (.input _) => none
  | .inr (.output j) => some (.output j)
  | .inl (.coupon q a i) => some (lowerCoupon G H q a i)
  | .inr (.coupon q a i) => some (upperCoupon G H q a i)

theorem restrict_original (p : Target G H) :
    restrictPort G H (original G H p) = some p := by
  cases p with
  | input _ | output _ => rfl
  | coupon q a i => induction q using Fin.addCases <;> simp [original,restrictPort,lowerCoupon,upperCoupon]

/-- The two original incidence tables, with their half-slab labels. -/
def originalEnds : StackBand G H × Base ≃ Original G H :=
  (Equiv.sumProdDistrib _ _ _).trans (G.ends.sumCongr H.ends)

/-- The original band and parameter end named by a surviving port. -/
def oldEnd (p : Target G H) : StackBand G H × Base := (originalEnds G H).symm (original G H p)

theorem unjoined_oldEnd (p : Target G H) :
    ¬ baseJoined G H (oldEnd G H p).1 (oldEnd G H p).2 := by
  have lower (u : Port k l G.coupons G.arity) (h : ∀ j, u ≠ .output j) :
      ¬ baseJoined G H (.inl (G.ends.symm u).1) (G.ends.symm u).2 := by
    rintro ⟨j,hj⟩
    exact h j (by simpa using hj)
  have upper (u : Port l m H.coupons H.arity) (h : ∀ j, u ≠ .input j) :
      ¬ baseJoined G H (.inr (H.ends.symm u).1) (H.ends.symm u).2 := by
    rintro ⟨j,hj⟩
    exact h j (by simpa using hj)
  cases p with
  | input i => exact lower (.input i) (by simp)
  | output i => exact upper (.output i) (by simp)
  | coupon q a i =>
    induction q using Fin.addCases with
    | left q => simp only [oldEnd,original,Fin.addCases_left]; exact lower _ (by simp)
    | right q => simp only [oldEnd,original,Fin.addCases_right]; exact upper _ (by simp)

/-- The new set of ports is in bijection with the old unjoined ends. -/
def equiv : Target G H ≃ {p : StackBand G H × Base // ¬ baseJoined G H p.1 p.2} := by
  refine Equiv.ofBijective (fun p ↦ ⟨oldEnd G H p,unjoined_oldEnd G H p⟩) ⟨?_,?_⟩
  · intro p q he
    have ho := (originalEnds G H).symm.injective (congrArg Subtype.val he)
    simpa only [restrict_original,Option.some.injEq] using congrArg (restrictPort G H) ho
  · rintro ⟨⟨b,a⟩,ha⟩
    have lift (p : Target G H) (h : original G H p = originalEnds G H (b,a)) :
        ∃ q : Target G H, (⟨oldEnd G H q,unjoined_oldEnd G H q⟩ :
          {u : StackBand G H × Base // ¬baseJoined G H u.1 u.2}) = ⟨(b,a),ha⟩ :=
      ⟨p,Subtype.ext ((originalEnds G H).symm_apply_eq.mpr h)⟩
    cases b with
    | inl b =>
      cases he : G.ends (b,a) with
      | input i => exact lift (.input i) (congrArg Sum.inl he.symm)
      | output i => exact (ha ⟨i,he⟩).elim
      | coupon q d i => exact lift (lowerCoupon G H q d i) ((original_lowerCoupon ..).trans (congrArg Sum.inl he.symm))
    | inr b =>
      cases he : H.ends (b,a) with
      | input i => exact (ha ⟨i,he⟩).elim
      | output i => exact lift (.output i) (congrArg Sum.inr he.symm)
      | coupon q d i => exact lift (upperCoupon G H q d i) ((original_upperCoupon ..).trans (congrArg Sum.inr he.symm))

end

end Turaev94.RibbonGraphs.StackPorts
