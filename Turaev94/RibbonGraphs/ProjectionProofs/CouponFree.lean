/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection

/-!
# Restricting projected words to tangles

A coupon-free word stays coupon-free along every derivation of word equivalence.
Each coupon slide and each belt move contains an elementary coupon on both sides.
This allows a derivation starting at a tangle word to use the tangle relations alone.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t s' t' : List (SignedColor C)} {f g : RibbonWord s t} {coupons : Bool}

namespace RibbonWord

namespace Projection

theorem couponFree_castBoundary (w : RibbonWord s t) (hs : s = s') (ht : t = t') :
    (w.castBoundary hs ht).CouponFree ↔ w.CouponFree := by
  cases hs
  cases ht
  rfl

end Projection

export Projection (couponFree_castBoundary)

end RibbonWord

private theorem FundamentalRelation.couponFree_both (h : FundamentalRelation f g) :
    f.CouponFree ∧ g.CouponFree := by
  cases h <;>
    simp [RibbonWord.braidTriple, RibbonWord.doubleCurl, RibbonWord.y, RibbonWord.CouponFree]

private theorem CouponRelation.couponFree_neither (h : CouponRelation f g) :
    ¬ f.CouponFree ∧ ¬ g.CouponFree := by
  cases h <;> simp [RibbonWord.CouponFree]

/-- All the strict monoidal laws and all the local moves preserve coupon-freeness. -/
theorem WordEquiv.couponFree_iff (h : WordEquiv coupons f g) : f.CouponFree ↔ g.CouponFree := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | idComp | compId | tensorId | tensorUnitLeft =>
    simp [RibbonWord.CouponFree]
  | assoc => exact and_assoc
  | interchange => exact and_and_and_comm
  | tensorAssoc =>
    rw [RibbonWord.couponFree_castBoundary]
    exact and_assoc
  | tensorUnitRight =>
    rw [RibbonWord.couponFree_castBoundary]
    exact ⟨And.left, fun h ↦ ⟨h, trivial⟩⟩
  | tangle h =>
    obtain ⟨hf, hg⟩ := h.couponFree_both
    exact ⟨fun _ ↦ hg, fun _ ↦ hf⟩
  | coupon _ h =>
    obtain ⟨hf, hg⟩ := h.couponFree_neither
    exact ⟨fun h ↦ (hf h).elim, fun h ↦ (hg h).elim⟩

/-- An equivalence starting at a coupon-free word is valid for either coupon flag. -/
theorem WordEquiv.of_couponFree {c : Bool} (h : WordEquiv coupons f g) (hf : f.CouponFree) :
    WordEquiv c f g := by
  induction h with
  | refl => exact .refl _
  | symm h ih => exact (ih (h.couponFree_iff.mpr hf)).symm
  | trans h _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ (h.couponFree_iff.mp hf))
  | comp _ _ ih₁ ih₂ => exact .comp (ih₁ hf.1) (ih₂ hf.2)
  | tensor _ _ ih₁ ih₂ => exact .tensor (ih₁ hf.1) (ih₂ hf.2)
  | idComp => exact .idComp _
  | compId => exact .compId _
  | assoc => exact .assoc _ _ _
  | tensorId => exact .tensorId _ _
  | interchange => exact .interchange _ _ _ _
  | tensorAssoc => exact .tensorAssoc _ _ _
  | tensorUnitLeft => exact .tensorUnitLeft _
  | tensorUnitRight => exact .tensorUnitRight _
  | tangle h => exact .tangle h
  | coupon _ h => exact (h.couponFree_neither.1 hf).elim

/-- A word equivalence with a coupon-free endpoint uses only tangle relations. -/
theorem WordEquiv.false_of_couponFree (h : WordEquiv coupons f g) (hf : f.CouponFree) :
    WordEquiv false f g := h.of_couponFree hf

namespace RibbonGraphs.StandardProjection

variable {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem LocalFeature.couponFree_read (e : LocalFeature G) (h : G.surface.coupons = 0) :
    e.read.2.2.CouponFree := by
  let free (w : (a : List (SignedColor C)) × (b : List (SignedColor C)) × RibbonWord a b) :=
    w.2.2.CouponFree
  change free e.read
  cases e with
  | crossing p q ho hp hq =>
    simp only [LocalFeature.read]
    split <;> exact RibbonWord.couponFree_crossing _ _ _
  | minimum p hp =>
    simp only [LocalFeature.read]
    split <;> simp [free, RibbonWord.cupNeg, RibbonWord.CouponFree]
  | maximum p hp =>
    simp only [LocalFeature.read]
    split <;> simp [free, RibbonWord.capNeg, RibbonWord.CouponFree]
  | coupon q => exact (Nat.not_lt_zero q.val (h ▸ q.isLt)).elim

/-- Reading slices of a geometric tangle introduces no elementary coupons. -/
theorem Slices.couponFree_readWord {a b} (S : Slices D a b) (h : G.surface.coupons = 0) :
    S.readWord.CouponFree := by
  induction S with
  | vertical => trivial
  | step slice _ ih => exact ⟨⟨⟨trivial, slice.feature.couponFree_read h⟩, trivial⟩, ih⟩

theorem SlicedProjection.couponFree_readWord {K : ColoredRibbonTangle C s t}
    {E : StandardProjection K.val} (d : E.SlicedProjection) : d.readWord.CouponFree :=
  d.slices.couponFree_readWord K.property

/-- An isotopic representative of a tangle has the same empty coupon index set. -/
theorem SlicedProjection.coupons_eq_zero_of_realization_eq (d : D.SlicedProjection)
    (K : ColoredRibbonTangle C s t) (h : d.realization = K.val.isotopyClass) :
    G.surface.coupons = 0 := by
  obtain ⟨_, ⟨m⟩⟩ := (G.isotopyClass_eq_iff K.val).mp h
  exact (Fin.equiv_iff_eq.mp ⟨m.coupons⟩).trans K.property

/-- Equality of graph realizations of coupon-free representatives also holds in the tangle
quotient. Both quotients use the same endpoint matching on their representatives. -/
theorem SlicedProjection.tangleClass_eq_of_realization_eq {K L : ColoredRibbonTangle C s t}
    {P : StandardProjection K.val} {Q : StandardProjection L.val}
    {d : P.SlicedProjection} {e : Q.SlicedProjection} (h : d.realization = e.realization) :
    (Quotient.mk _ K : RibbonTangleHom C s t) = Quotient.mk _ L :=
  RibbonTangleHom.toRibbonGraphHom_injective h

/-- For words read from tangles, the two move systems induce the same equivalence. -/
theorem SlicedProjection.wordEquiv_true_iff_false {K L : ColoredRibbonTangle C s t}
    {P : StandardProjection K.val} {Q : StandardProjection L.val}
    (d : P.SlicedProjection) (e : Q.SlicedProjection) :
    WordEquiv true d.readWord e.readWord ↔ WordEquiv false d.readWord e.readWord :=
  ⟨fun h ↦ h.false_of_couponFree d.couponFree_readWord,
   fun h ↦ h.of_couponFree d.couponFree_readWord⟩

/-- For a tangle, existence of a sliced graph representative is equivalent to existence
in the tangle quotient with the same geometric realization and a coupon-free word. -/
theorem exists_graph_slicing_iff_exists_tangle_slicing (K : ColoredRibbonTangle C s t) :
    (∃ (G : ColoredRibbonSurface C s t) (P : StandardProjection G) (d : P.SlicedProjection),
      d.realization = K.val.isotopyClass) ↔
    ∃ (L : ColoredRibbonTangle C s t) (P : StandardProjection L.val) (d : P.SlicedProjection),
      d.realization = K.val.isotopyClass ∧ d.readWord.CouponFree ∧
      (Quotient.mk _ L : RibbonTangleHom C s t) = Quotient.mk _ K := by
  constructor
  · rintro ⟨G, P, d, h⟩
    let L : ColoredRibbonTangle C s t := ⟨G, d.coupons_eq_zero_of_realization_eq K h⟩
    exact ⟨L, P, d, h, d.slices.couponFree_readWord L.property,
      RibbonTangleHom.toRibbonGraphHom_injective h⟩
  · rintro ⟨L, P, d, h, _⟩
    exact ⟨L.val, P, d, h⟩

end RibbonGraphs.StandardProjection

end Turaev94
