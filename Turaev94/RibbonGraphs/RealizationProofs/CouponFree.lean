/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.ProjectionProofs.CouponFree

/-!
# Restricting word equivalence to tangles

The local tangle moves preserve absence of coupons in both directions. Neither side of a
coupon move is coupon-free. Consequently a derivation starting from a tangle word restricts
to the coupon-free presentation, including at intermediate words in a transitivity step.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {f g : RibbonWord s t} {mode : Bool}

namespace RibbonWord

namespace Realization

@[simp]
theorem couponFree_castBoundary {s' t' : List (SignedColor C)}
    (hs : s = s') (ht : t = t') (w : RibbonWord s t) :
    (w.castBoundary hs ht).CouponFree ↔ w.CouponFree :=
  Projection.couponFree_castBoundary w hs ht

end Realization

export _root_.Turaev94.RibbonWord.Realization (couponFree_castBoundary)

end RibbonWord

theorem FundamentalRelation.couponFree (h : FundamentalRelation f g) : f.CouponFree ∧ g.CouponFree := by
  cases h <;> simp [CouponFree, braidTriple, doubleCurl, y]

theorem CouponRelation.not_couponFree (h : CouponRelation f g) : ¬f.CouponFree ∧ ¬g.CouponFree := by
  cases h <;> simp [CouponFree]

namespace WordEquiv

namespace Realization

theorem couponFree_iff (h : WordEquiv mode f g) : f.CouponFree ↔ g.CouponFree :=
  WordEquiv.couponFree_iff h

/-- A coupon-free word can use only the monoidal and tangle relations in a derivation. -/
theorem of_couponFree (h : WordEquiv mode f g) (hf : f.CouponFree) : WordEquiv false f g :=
  WordEquiv.false_of_couponFree h hf

end Realization

export _root_.Turaev94.WordEquiv.Realization (couponFree_iff of_couponFree)

end WordEquiv

/-- Tangle derivations also hold in the presentation allowing coupon moves. -/
theorem WordEquiv.allow_coupons (h : WordEquiv mode f g) : WordEquiv true f g := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂
  | idComp => exact .idComp _
  | compId => exact .compId _
  | assoc => exact .assoc ..
  | tensorId => exact .tensorId ..
  | interchange => exact .interchange ..
  | tensorAssoc => exact .tensorAssoc ..
  | tensorUnitLeft => exact .tensorUnitLeft _
  | tensorUnitRight => exact .tensorUnitRight _
  | tangle h => exact .tangle h
  | coupon _ h => exact .coupon rfl h

namespace RibbonGraphs.StandardProjection

variable {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem feature_couponFree_iff (F : LocalFeature G) :
    F.read.2.2.CouponFree ↔ ∀ q, F.event ≠ .coupon q := by
  let free (r : (a : List (SignedColor C)) × (b : List (SignedColor C)) × RibbonWord a b) :=
    r.2.2.CouponFree
  have either {v w} (hc : Prop) [Decidable hc] (hv : free v) (hw : free w) :
      free (if hc then v else w) := by split <;> assumption
  cases F with
  | crossing p q h hp hq =>
    refine ⟨fun _ _ he ↦ (by cases he), fun _ ↦ ?_⟩
    exact either _ (couponFree_crossing ..) (couponFree_crossing ..)
  | minimum p h | maximum p h =>
    refine ⟨fun _ _ he ↦ (by cases he), fun _ ↦ ?_⟩
    apply either <;> simp [free, CouponFree, cupNeg, capNeg]
  | coupon q =>
    simp [LocalFeature.event, LocalFeature.read, CouponFree]

theorem Slices.couponFree_iff {a b : List (SignedColor C)} (S : Slices D a b) :
    S.readWord.CouponFree ↔ ∀ q, Event.coupon q ∉ S.events := by
  induction S with
  | vertical => simp [Slices.readWord, Slices.events, CouponFree]
  | step S rest ih =>
    simp only [Slices.readWord, HorizontalSlice.word, CouponFree, true_and, and_true,
      feature_couponFree_iff, ih, Slices.events, List.mem_cons, not_or]
    constructor
    · exact fun ⟨h, j⟩ q ↦ ⟨(h q).symm, j q⟩
    · exact fun h ↦ ⟨fun q he ↦ (h q).1 he.symm, fun q ↦ (h q).2⟩

/-- The read word is coupon-free exactly when the surface itself has no coupons. -/
theorem SlicedProjection.couponFree_iff (d : SlicedProjection D) :
    d.readWord.CouponFree ↔ G.surface.coupons = 0 := by
  rw [SlicedProjection.readWord, Slices.couponFree_iff]
  constructor
  · intro h
    by_contra! hpos
    exact h ⟨0, Nat.pos_of_ne_zero hpos⟩ ((d.complete _).mpr trivial)
  · intro h q
    exact Fin.elim0 (q.cast h)

end RibbonGraphs.StandardProjection

end Turaev94
