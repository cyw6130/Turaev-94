/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.MarkedFeatures
public import Turaev94.KirbyCalculus.InvarianceProofs.MarkedWord

/-!
# The marked letter of a horizontal feature

Crossing signs refer to the height slopes of the unoriented sheets. A bend
reads the sign of the horizontal tangent of its directed core, and a coupon
retains the colors at its ordered band attachments.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection SignedColor RibbonWord
open scoped StrandMark ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G : ColoredRibbonSurface C [] []}

/-- The geometric local data shared by all interpretations of a fixed drawing. -/
inductive MarkedLetter (G : ColoredRibbonSurface C [] [])
  | cross (sign : CrossingSign) (a b : SignedColor (StrandMark G.surface.Strand))
  | bend (cup positive : Bool) (a : StrandMark G.surface.Strand)
  | coupon (q : Fin G.surface.coupons)

namespace MarkedLetter

/-- Convert the local geometry to a mark, recording the two bend signs separately. -/
noncomputable def ofFeature : LocalFeature (markedSurface G) → MarkedLetter G
  | .crossing p q _ hp hq =>
    let slope (p : G.surface.CorePoint) := (G.surface.tangent p).1 / (G.surface.tangent p).2
    if slope q < slope p then .cross .pos (regularColor _ p hp) (regularColor _ q hq)
    else .cross .neg (regularColor _ q hq) (regularColor _ p hp)
  | .minimum p _ => .bend true (decide (0 < G.surface.direction p.1 * (G.surface.tangent p).1))
      (StandardProjection.strandColor (markedSurface G) p.1)
  | .maximum p _ => .bend false (decide (0 < G.surface.direction p.1 * (G.surface.tangent p).1))
      (StandardProjection.strandColor (markedSurface G) p.1)
  | .coupon q => .coupon q

/-- Read an extremum at either orientation. -/
def bendWord (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :
    Bool → Bool → C → WordReading C
  | true, true, X => ⟨_,_,.ofGenerator (.cup X)⟩
  | true, false, X => ⟨_,_,.cupNeg X⟩
  | false, true, X => ⟨_,_,.ofGenerator (.cap X)⟩
  | false, false, X => ⟨_,_,.capNeg X⟩

/-- Read the original word over the category of marks. -/
def markedWord : MarkedLetter G → WordReading (StrandMark G.surface.Strand)
  | .cross sign a b => ⟨_,_,crossing sign a b⟩
  | .bend cup pos a => bendWord _ cup pos a
  | .coupon q => ⟨_,_,.ofGenerator (.coupon ((markedSurface G).couponColor q))⟩

/-- The corresponding word over the ribbon category after the indicated annular changes. -/
def interpretedWord (z : ∀ a, StrandDuality (G.annulusColor a)) : MarkedLetter G → WordReading C
  | .cross sign a b => ⟨_,_,crossing sign (AnnularInterpretation.read z a) (AnnularInterpretation.read z b)⟩
  | .bend cup pos a => bendWord C cup (pos ^^ (annularStrandDuality z a).reversed) (annularStrandDuality z a).color
  | .coupon q => ⟨_,_,.ofGenerator (.coupon (G.couponColor q))⟩

private theorem bendWord_min {A : Type*} [Category* A] [MonoidalCategory A] [RightRigidCategory A] (p : Prop) [Decidable p] (X : A) :
    bendWord A true (decide p) X = (if p then ⟨_,_,.ofGenerator (.cup X)⟩ else ⟨_,_,.cupNeg X⟩) := by
  by_cases h : p <;> simp [h, bendWord]

private theorem bendWord_max {A : Type*} [Category* A] [MonoidalCategory A] [RightRigidCategory A] (p : Prop) [Decidable p] (X : A) :
    bendWord A false (decide p) X = (if p then ⟨_,_,.ofGenerator (.cap X)⟩ else ⟨_,_,.capNeg X⟩) := by
  by_cases h : p <;> simp [h, bendWord]

theorem markedWord_ofFeature (e : LocalFeature (markedSurface G)) :
    (ofFeature e).markedWord = e.read := by
  cases e with
  | crossing => simp only [ofFeature, LocalFeature.read]; split <;> rfl
  | minimum => apply bendWord_min
  | maximum => apply bendWord_max
  | coupon => rfl

private theorem horizontal_ne_zero (D : StandardProjection G) (p : G.surface.CorePoint)
    (h : IsLocalMin (G.surface.heightFunction p.1) p.2.val ∨ IsLocalMax (G.surface.heightFunction p.1) p.2.val) :
    (G.surface.tangent p).1 ≠ 0 := by
  have sm : ContDiff ℝ (⊤ : ℕ∞) (G.surface.projectedCore p.1) := by
    have pic : ContDiff ℝ (⊤ : ℕ∞) picture := contDiff_fst.prodMk contDiff_snd.snd
    apply pic.comp
    rcases p with ⟨b | a,t⟩
    · exact (G.surface.band b).smooth.comp (contDiff_const.prodMk contDiff_id)
    · exact (G.surface.annulus a).smooth.comp (contDiff_id.prodMk contDiff_const)
  have dv := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val
    (sm.differentiable (by decide) p.2.val).hasDerivAt).deriv
  have zero := h.elim IsLocalMin.deriv_eq_zero IsLocalMax.deriv_eq_zero
  exact fun hh ↦ D.regular p (Prod.ext hh (dv.symm.trans zero))

private theorem bend_direction (z : ∀ a, StrandDuality (G.annulusColor a)) (p : G.surface.CorePoint)
    (hn : (G.surface.tangent p).1 ≠ 0) :
    decide (0 < (AnnularInterpretation.surface z).surface.direction (AnnularInterpretation.point z p).1 *
      ((AnnularInterpretation.surface z).surface.tangent (AnnularInterpretation.point z p)).1) =
      (decide (0 < G.surface.direction p.1 * (G.surface.tangent p).1) ^^
      (annularStrandDuality z (StandardProjection.strandColor (markedSurface G) p.1)).reversed) := by
  rw [tangent_changeAnnuliPoint]
  rcases p with ⟨b | a,t⟩
  · exact (Bool.xor_false _).symm
  · generalize hv : (G.surface.tangent ⟨.inr a,t⟩).1 = v at hn ⊢
    change decide (0 < (if (G.surface.annulus a).increasing ^^ (z a).reversed then (1:ℝ) else -1) * v) =
      (decide (0 < (if (G.surface.annulus a).increasing then (1:ℝ) else -1) * v) ^^ (z a).reversed)
    cases (G.surface.annulus a).increasing <;> cases (z a).reversed <;>
      rcases hn.lt_or_gt with h | h <;> simp_all [not_lt_of_gt]

private theorem color_point (z : ∀ a, StrandDuality (G.annulusColor a)) (p : G.surface.CorePoint) :
    StandardProjection.strandColor (AnnularInterpretation.surface z) (AnnularInterpretation.point z p).1 =
      (annularStrandDuality z (StandardProjection.strandColor (markedSurface G) p.1)).color := by
  rcases p with ⟨_ | _,_⟩ <;> rfl

theorem interpretedWord_ofFeature (D : StandardProjection G) (z : ∀ a, StrandDuality (G.annulusColor a))
    (e : LocalFeature (markedSurface G)) :
    (ofFeature e).interpretedWord z = (AnnularInterpretation.feature z e).read := by
  cases e with
  | crossing p q h hp hq =>
    simp only [ofFeature, AnnularInterpretation.feature, LocalFeature.read, tangent_changeAnnuliPoint]
    split <;> simp only [interpretedWord] <;>
      rw [AnnularInterpretation.regularColor_point z p hp _, AnnularInterpretation.regularColor_point z q hq _]
  | minimum p h =>
    have eq := bend_direction z p (horizontal_ne_zero D p (.inl h.2))
    simp only [ofFeature, interpretedWord, AnnularInterpretation.feature, LocalFeature.read, ← eq]
    rw [color_point z p]
    apply bendWord_min
  | maximum p h =>
    have eq := bend_direction z p (horizontal_ne_zero D p (.inr h.2))
    simp only [ofFeature, interpretedWord, AnnularInterpretation.feature, LocalFeature.read, ← eq]
    rw [color_point z p]
    apply bendWord_max
  | coupon q => rfl

end MarkedLetter
end Turaev94.KirbyCalculus
