/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedTensorRealization
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedCompRealization
public import Turaev94.RibbonGraphs.RealizationProofs.OppositeBend
public import Turaev94.RibbonGraphs.RealizationProofs.CurlSlicing
public import Turaev94.RibbonGraphs.RealizationProofs.Elementary
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedBendRealization

/-!
# Realizations and decompositions into elementary horizontal events

Read a word as a sequence of padded elementary events. Stacking the realized
strips gives a ribbon graph for every word. When the word is coupon-free,
the realization also gives a class in the ribbon tangle quotient.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory RibbonGraphs StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- Every elementary generator realizes its prescribed smooth representative. -/
theorem realizes_ofGenerator (e : RibbonGenerator s t) :
    (ofGenerator e).Realizes e.geometricRepresentative.isotopyClass := by
  cases e with
  | x sign V W => exact Crossing.realizes_x sign V W
  | z sign V W => exact Crossing.realizes_z sign V W
  | twist sign V => exact Curl.realizes_twist sign V
  | cup V => exact SlicedBend.realizes_cup V
  | cap V => exact SlicedBend.realizes_cap V
  | coupon f => exact ElementaryCoupon.realizes_coupon f

/-- The prescribed representative of a coupon-free generator has no coupons. -/
theorem geometricRepresentative_coupons {e : RibbonGenerator s t} (he : (ofGenerator e).CouponFree) :
    e.geometricRepresentative.surface.coupons = 0 := by
  cases e with
  | x sign V W | z sign V W => cases sign <;> rfl
  | twist sign V => cases sign <;> rfl
  | cup V | cap V => rfl
  | coupon => exact he.elim

/-- The tangle class of a coupon-free generator has a slicing with the coupon moves disabled. -/
theorem realizesTangle_ofGenerator (e : RibbonGenerator s t) (he : (ofGenerator e).CouponFree) :
    (ofGenerator e).RealizesTangle (Quotient.mk _ ⟨e.geometricRepresentative,geometricRepresentative_coupons he⟩) :=
  ((ofGenerator e).realizesTangle_iff _).mpr (realizes_ofGenerator e)

/-- A realization of the normalized sequence of events realizes the original word. -/
theorem realizes_ofWord_iff (w : RibbonWord s t) (g : RibbonGraphHom C s t) :
    (SlicedDiagram.ofWord w).word.Realizes g ↔ w.Realizes g :=
  (SlicedDiagram.ofWord_word w).realizes_iff g

theorem realizesTangle_ofWord_iff (w : RibbonWord s t) (g : RibbonTangleHom C s t) :
    (SlicedDiagram.ofWord w).word.RealizesTangle g ↔ w.RealizesTangle g := by
  rw [realizesTangle_iff, realizesTangle_iff, realizes_ofWord_iff]

/-- Existence for a coupon-free word is equivalent in the two geometric quotients. -/
theorem exists_realizesTangle_iff_exists_realizes (w : RibbonWord s t) (hw : w.CouponFree) :
    (∃ g : RibbonTangleHom C s t, w.RealizesTangle g) ↔ (∃ g : RibbonGraphHom C s t, w.Realizes g) := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g.toRibbonGraphHom,(w.realizesTangle_iff g).mp hg⟩
  · rintro ⟨g,hg⟩
    obtain ⟨k,_,hk⟩ := hg.exists_tangle hw
    exact ⟨k,hk⟩

/-- Every local strip, including both opposite bends and the two derived
orientations of crossings, has a geometric realization. -/
theorem _root_.Turaev94.SliceEvent.exists_realizes (e : SliceEvent s t) : ∃ g, e.word.Realizes g := by
  have graph {s t : List (SignedColor C)} {f : RibbonWord s t} {k : RibbonTangleHom C s t} (h : f.RealizesTangle k) :
      ∃ g, f.Realizes g := ⟨_,(f.realizesTangle_iff k).mp h⟩
  cases e with
  | generator e => exact ⟨_,realizes_ofGenerator e⟩
  | cupNeg V => exact graph (QuadraticBend.realizesTangle_cupNeg V)
  | capNeg V => exact graph (QuadraticBend.realizesTangle_capNeg V)
  | t sign V W => exact graph (Crossing.realizesTangle_crossing sign (.up V) (.up W))
  | y sign V W =>
    cases sign
    · exact graph (Crossing.realizesTangle_crossing .neg (.up V) (.down W))
    · exact graph (Crossing.realizesTangle_crossing .pos (.up V) (.down W))

/-- Arbitrary ordinary strands can flank any elementary horizontal event. -/
theorem _root_.Turaev94.SliceEvent.exists_realizes_padded (e : SliceEvent s t) (l r : List (SignedColor C)) :
    ∃ k, (((RibbonWord.id l).tensor e.word).tensor (.id r)).Realizes k := by
  obtain ⟨_,h⟩ := e.exists_realizes
  obtain ⟨_,h'⟩ := (realizes_id l).exists_tensor h
  exact h'.exists_tensor (realizes_id r)

/-- For existence on all words it suffices to stack a single padded elementary strip
below an already sliced upper diagram. -/
theorem exists_realizes_of_strip_stacking (w : RibbonWord s t)
    (stack : ∀ {a b c : List (SignedColor C)} (l r : List (SignedColor C)) (e : SliceEvent a b)
      {A : ColoredRibbonSurface C ((l++a)++r) ((l++b)++r)} {B : ColoredRibbonSurface C ((l++b)++r) c}
      {D : StandardProjection A} {E : StandardProjection B} (d : SlicedProjection D) (f : SlicedProjection E),
      WordEquiv true d.readWord (((RibbonWord.id l).tensor e.word).tensor (.id r)) →
      ∃ (J : ColoredRibbonSurface C ((l++a)++r) c) (P : StandardProjection J) (n : SlicedProjection P),
        WordEquiv true n.readWord (d.readWord.comp f.readWord)) :
    ∃ g, w.Realizes g := by
  have go {a b : List (SignedColor C)} (x : SlicedDiagram a b) : ∃ g, x.word.Realizes g := by
    induction x with
    | vertical => exact ⟨_,realizes_id _⟩
    | step l r e rest ih =>
      obtain ⟨_,A,D,d,_,hd⟩ := e.exists_realizes_padded l r
      obtain ⟨_,B,E,f,_,hf⟩ := ih
      obtain ⟨J,P,n,hn⟩ := stack l r e d f hd
      exact ⟨J.isotopyClass,J,P,n,rfl,hn.trans (.comp hd hf)⟩
  obtain ⟨g,h⟩ := go (SlicedDiagram.ofWord w)
  exact ⟨g,(realizes_ofWord_iff w g).mp h⟩

/-- Every ribbon word admits a realization in the geometric ribbon graph quotient. -/
theorem exists_realizes (w : RibbonWord s t) : ∃ g : RibbonGraphHom C s t, w.Realizes g := by
  apply w.exists_realizes_of_strip_stacking
  intro a b c l r e A B D E d f _
  obtain ⟨J,P,n,_,hn⟩ := d.exists_sliced_stack f
  exact ⟨J,P,n,hn.allow_coupons⟩

/-- A coupon-free word admits a realization in the geometric ribbon tangle quotient. -/
theorem exists_realizesTangle (w : RibbonWord s t) (hw : w.CouponFree) :
    ∃ g : RibbonTangleHom C s t, w.RealizesTangle g :=
  (w.exists_realizesTangle_iff_exists_realizes hw).mpr w.exists_realizes

end Turaev94.RibbonWord
