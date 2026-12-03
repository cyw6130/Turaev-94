/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.ThroughIsotopy
public import Turaev94.RibbonGraphs.RealizationProofs.CrossingCancellation
public import Turaev94.RibbonGraphs.RealizationProofs.TwistCancellation
public import Turaev94.RibbonGraphs.RealizationProofs.Elementary
import Mathlib.Data.Fin.Rev

/-!
# Colored ambient isotopies for inverse pairs of twists and crossings

The height-dependent motions send the entire vertical diagram to any decorated stack of
the two displayed elementary representatives. Through-band matching transports oriented
supports, directed starting bases and the individual colors. Both orders of the inverse
relations are covered by allowing arbitrary signed twist counts and crossing depths.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

namespace Twist

def throughBands (n : ℤ) (a : SignedColor C) :
    ThroughBands (Fin 1) (coloredTangle n a).val.surface (coloredTangle (-n) a).val.surface where
  lower := Equiv.refl _
  upper := Equiv.refl _
  paired i := ⟨i,rfl,rfl⟩
  seam _ := rfl
  free i := ⟨.bottom,by rintro ⟨_,he⟩; cases he⟩

/-- The entire colored stack of a twist and its opposite is ambient isotopic to the
vertical tangle, for arbitrary integer twist counts and either core direction. -/
theorem ambientIsotopic_inverse_stack (n : ℤ) (a : SignedColor C)
    {K : ColoredRibbonSurface C [a] [a]}
    (S : StackedRepresentative (coloredTangle n a).val (coloredTangle (-n) a).val K) :
    AmbientIsotopic (verticalTangle [a]).val K := by
  apply ThroughBands.ambientIsotopic_vertical (G := (coloredTangle n a).val) (H := (coloredTangle (-n) a).val) (throughBands n a) S (cancellationIsotopy n) rfl rfl rfl rfl
  · intro i
    change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · intro i p hp
    change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact cancellationIsotopy_lower n p.1 p.2 hp.2.2
  · intro i p hp
    change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact cancellationIsotopy_upper n p.1 p.2 hp.2.1

end Twist

namespace Crossing

def throughBands (d : ℝ) (hd : d ≠ 0) (a b : SignedColor C) :
    ThroughBands (Fin 2) (crossingTangle d hd a b).val.surface
      (crossingTangle (-d) (neg_ne_zero.mpr hd) b a).val.surface where
  lower := Equiv.refl _
  upper := Fin.revPerm
  paired i := ⟨i.rev,by change Sum.inl i = Sum.inl i.rev.rev; rw [Fin.rev_rev],rfl⟩
  seam _ := rfl
  free i := ⟨.bottom,by rintro ⟨_,he⟩; cases he⟩

/-- Reidemeister II on the actual colored rectangular bands, with either overpass
and all four choices of the two core directions. -/
theorem ambientIsotopic_inverse_stack (d : ℝ) (hd : d ≠ 0) (a b : SignedColor C)
    {K : ColoredRibbonSurface C [a,b] [a,b]}
    (S : StackedRepresentative (crossingTangle d hd a b).val
      (crossingTangle (-d) (neg_ne_zero.mpr hd) b a).val K) :
    AmbientIsotopic (verticalTangle [a,b]).val K := by
  apply ThroughBands.ambientIsotopic_vertical (G := (crossingTangle d hd a b).val)
    (H := (crossingTangle (-d) _ b a).val) (throughBands d hd a b) S (inversePairIsotopy d) rfl rfl rfl rfl
  · intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  · intro i p hp
    exact inversePairIsotopy_lower d hd i hp.1 hp.2.2
  · intro i p hp
    exact inversePairIsotopy_upper d hd i hp.1 hp.2.1

end Crossing

/-- The cancelling downward crossing words realize every geometric stack of the two
oppositely signed canonical representatives. -/
theorem realizes_inverse_crossings (sign : CrossingSign) (V W : C)
    {K : ColoredRibbonSurface C [.down V,.down W] [.down V,.down W]}
    (S : StackedRepresentative (RibbonGenerator.x sign V W).geometricRepresentative
      (RibbonGenerator.x sign.reverse W V).geometricRepresentative K) :
    ((RibbonWord.xCross sign V W).comp (RibbonWord.xCross sign.reverse W V)).Realizes K.isotopyClass := by
  have he : WordEquiv true ((RibbonWord.xCross sign V W).comp (RibbonWord.xCross sign.reverse W V))
      (.id [.down V,.down W]) := by
    cases sign
    · exact .tangle (.crossPosNeg ..)
    · exact .tangle (.crossNegPos ..)
  have iso : AmbientIsotopic (verticalTangle [.down V,.down W]).val K := by
    cases sign
    · exact Crossing.ambientIsotopic_inverse_stack 1 one_ne_zero _ _ S
    · change StackedRepresentative (crossingTangle (-1) _ (.down V) (.down W)).val
        (crossingTangle 1 _ (.down W) (.down V)).val K at S
      apply Crossing.ambientIsotopic_inverse_stack (-1) (by norm_num)
      simpa only [neg_neg] using S
  obtain ⟨L,D,d,hg,hw⟩ := RibbonWord.realizes_id [.down V,.down W]
  exact ⟨L,D,d,hg.trans (((verticalTangle _).val.isotopyClass_eq_iff K).mpr iso),hw.trans he.symm⟩

/-- The two twist-inverse words realize every geometric stack of the canonical
helicoids with the indicated signs. -/
theorem realizes_inverse_twists (sign : CrossingSign) (V : C)
    {K : ColoredRibbonSurface C [.down V] [.down V]}
    (S : StackedRepresentative (RibbonGenerator.twist sign V).geometricRepresentative
      (RibbonGenerator.twist sign.reverse V).geometricRepresentative K) :
    ((RibbonWord.twist sign V).comp (RibbonWord.twist sign.reverse V)).Realizes K.isotopyClass := by
  have he : WordEquiv true ((RibbonWord.twist sign V).comp (RibbonWord.twist sign.reverse V))
      (.id [.down V]) := by
    cases sign
    · exact .tangle (.twistPosNeg ..)
    · exact .tangle (.twistNegPos ..)
  have iso : AmbientIsotopic (verticalTangle [.down V]).val K := by
    cases sign
    · exact Twist.ambientIsotopic_inverse_stack 1 _ S
    · exact Twist.ambientIsotopic_inverse_stack (-1) _ S
  obtain ⟨L,D,d,hg,hw⟩ := RibbonWord.realizes_id [.down V]
  exact ⟨L,D,d,hg.trans (((verticalTangle _).val.isotopyClass_eq_iff K).mpr iso),hw.trans he.symm⟩

end

end Turaev94.RibbonGraphs
