/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Juxtaposition
import Turaev94.RibbonGraphs.JuxtaposedSurface
import Turaev94.RibbonGraphs.CategoryProofs.StackColors
import Turaev94.RibbonGraphs.CategoryProofs.LateralMatching
import Turaev94.RibbonGraphs.CategoryProofs.StackMatching

/-!
# Coupon-free classes in the ribbon graph homs

Coupon count is an ambient isotopy invariant and adds under both geometric
operations. Its zero fiber is canonically the quotient of the coupon-free
representatives, with the forgetful map as its inclusion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u : List (SignedColor C)}

/-- Number of coupons in an isotopy class of colored ribbon graphs. -/
def RibbonGraphHom.couponCount : RibbonGraphHom C s t → ℕ :=
  Quotient.lift (fun G ↦ G.surface.coupons) fun _ _ ⟨_, ⟨m⟩⟩ ↦ by
    simpa only [Fintype.card_fin] using Fintype.card_congr m.coupons

@[simp] theorem ColoredRibbonSurface.couponCount_isotopyClass (G : ColoredRibbonSurface C s t) :
    G.isotopyClass.couponCount = G.surface.coupons := rfl

@[simp] theorem RibbonTangleHom.couponCount_toRibbonGraphHom (g : RibbonTangleHom C s t) :
    g.toRibbonGraphHom.couponCount = 0 := by
  induction g using Quotient.inductionOn with | _ g => exact g.property

theorem RibbonGraphHom.couponCount_eq_zero_iff (g : RibbonGraphHom C s t) :
    g.couponCount = 0 ↔ ∃ t : RibbonTangleHom C s t, t.toRibbonGraphHom = g := by
  constructor
  · induction g using Quotient.inductionOn with
    | _ G => exact fun h ↦ ⟨Quotient.mk _ ⟨G,h⟩, rfl⟩
  · rintro ⟨h,rfl⟩
    exact h.couponCount_toRibbonGraphHom

/-- The coupon-free quotient identifies with the zero fiber of coupon count. -/
noncomputable def RibbonTangleHom.equivZeroCoupons :
    RibbonTangleHom C s t ≃ {g : RibbonGraphHom C s t // g.couponCount = 0} :=
  Equiv.ofBijective (fun t ↦ ⟨t.toRibbonGraphHom, t.couponCount_toRibbonGraphHom⟩)
    ⟨fun _ _ h ↦ toRibbonGraphHom_injective (congrArg Subtype.val h), fun ⟨g,h⟩ ↦ by
      obtain ⟨t,ht⟩ := (g.couponCount_eq_zero_iff).mp h
      exact ⟨t, Subtype.ext ht⟩⟩

@[simp] theorem RibbonTangleHom.coe_equivZeroCoupons (g : RibbonTangleHom C s t) :
    (equivZeroCoupons g).val = g.toRibbonGraphHom := rfl

theorem StackedRepresentative.couponCount_eq {G : ColoredRibbonSurface C r s}
    {H : ColoredRibbonSurface C s t} {L : ColoredRibbonSurface C r t} (K : StackedRepresentative G H L) :
    L.isotopyClass.couponCount = G.isotopyClass.couponCount + H.isotopyClass.couponCount :=
  K.coupons_eq_add G H

theorem IsJuxtaposition.couponCount_eq {G : ColoredRibbonSurface C r s}
    {H : ColoredRibbonSurface C t u} {L : ColoredRibbonSurface C (r ++ t) (s ++ u)}
    (K : IsJuxtaposition G H L) :
    L.isotopyClass.couponCount = G.isotopyClass.couponCount + H.isotopyClass.couponCount := by
  obtain ⟨J⟩ := K
  simpa only [ColoredRibbonSurface.couponCount_isotopyClass, Fintype.card_sum, Fintype.card_fin]
    using (Fintype.card_congr J.coupons).symm

/-- For fixed coupon-free inputs, each realized vertical stack lifts uniquely to a tangle class. -/
theorem StackedRepresentative.existsUnique_tangleClass (G : ColoredRibbonTangle C r s)
    (H : ColoredRibbonTangle C s t) {L : ColoredRibbonSurface C r t}
    (K : StackedRepresentative G.val H.val L) :
    ∃! g : RibbonTangleHom C r t, g.toRibbonGraphHom = L.isotopyClass := by
  have h := K.couponCount_eq
  rw [ColoredRibbonSurface.couponCount_isotopyClass G.val, G.property,
    ColoredRibbonSurface.couponCount_isotopyClass H.val, H.property, Nat.zero_add] at h
  obtain ⟨g,hg⟩ := (L.isotopyClass.couponCount_eq_zero_iff).mp h
  exact ⟨g, hg, fun x hx ↦ RibbonTangleHom.toRibbonGraphHom_injective (hx.trans hg.symm)⟩

/-- All juxtaposed representatives of two given tangles determine one tangle class. -/
theorem existsUnique_juxtaposition_tangleClass (G : ColoredRibbonTangle C r s)
    (H : ColoredRibbonTangle C t u) :
    ∃! g : RibbonTangleHom C (r ++ t) (s ++ u),
      ∃ L : ColoredRibbonSurface C (r ++ t) (s ++ u),
        IsJuxtaposition G.val H.val L ∧ g.toRibbonGraphHom = L.isotopyClass := by
  let K := G.juxtapose H
  have hK : IsJuxtaposition G.val H.val K.val := G.val.isJuxtaposition_juxtapose H.val
  refine ⟨Quotient.mk _ K, ⟨K.val,hK,rfl⟩, ?_⟩
  rintro g ⟨L,hL,hg⟩
  exact RibbonTangleHom.toRibbonGraphHom_injective (hg.trans (hL.isotopyClass_eq hK))

end Turaev94.RibbonGraphs
