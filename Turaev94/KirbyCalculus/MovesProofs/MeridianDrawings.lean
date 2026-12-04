/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.RibbonWindow
public import Turaev94.KirbyCalculus.MovesProofs.TwistMultiplicity
public import Turaev94.KirbyCalculus.InvarianceProofs.Descent
import Turaev94.KirbyCalculus.InvarianceProofs.MeridianValue
import Turaev94.KirbyCalculus.InvarianceProofs.Normalization

/-!
# Surgery evaluation for a displayed meridian window

The exterior consists of four geometric tangles. Choose a slicing for each
of them once. Closing the identity and the colored meridian in these
surfaces then permits the meridian color sum even when the fiber contains
several strands belonging to the same component.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection RibbonWord TauCeti
open ColoredSurgeryProjection

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
  (F : ModularCategory K C I) {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)}

/-- The geometric closure in Figure II.3.4 for a fixed assignment of the
old surgery colors, with a common exterior for all colors of the meridian. -/
structure MeridianWindow (before : ColoredRibbonSurface C [] []) (after : I → ColoredRibbonSurface C [] []) where
  strands : List (SignedColor C)
  lowerLeft : List (SignedColor C)
  upperLeft : List (SignedColor C)
  lowerRight : List (SignedColor C)
  upperRight : List (SignedColor C)
  left : ColoredRibbonSurface C lowerLeft upperLeft
  right : ColoredRibbonSurface C lowerRight upperRight
  below : ColoredRibbonSurface C [] ((lowerLeft++strands)++lowerRight)
  above : ColoredRibbonSurface C ((upperLeft++strands)++upperRight) []
  meridian : I → ColoredRibbonSurface C strands strands
  realizes_meridian : ∀ i, (positiveMeridianBlock strands (F.obj i)).Realizes (meridian i).isotopyClass
  straight : ClosesInExterior left right below above (verticalTangle strands).val before
  turned : ∀ i, ClosesInExterior left right below above (meridian i) (after i)

/-- The normalized value is invariant for any bundle whose closed drawings
exhibit the geometric meridian window. Only the exterior pieces need general
slicings. The move supplies the full signature correction. -/
theorem FennRourkeInsertion.normalizedKirbySum_eq_of_meridianWindow (h : FennRourkeInsertion P Q)
    (rank : F.RankChoice) (D Δ : Kˣ) (hD : D.val = rank.D) (hΔ : Δ.val = F.anomaly)
    (slice : ∀ {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t),
      ∃ (H : ColoredRibbonSurface C s t) (A : StandardProjection H) (d : A.SlicedProjection), d.realization = G.isotopyClass)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {A : StandardProjection G}
      {B : StandardProjection H} (d : A.SlicedProjection) (e : B.SlicedProjection),
      d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin (m+1) → I) → ColoredSurgeryProjection Q (F.obj ∘ c))
    (window : ∀ c, Nonempty (MeridianWindow F (p c).whole
      (fun i ↦ (q (Fin.cons i c ∘ h.components.symm)).whole))) :
    normalizedKirbySum F.toTuraevColors D Δ p = normalizedKirbySum F.toTuraevColors D Δ q := by
  have word {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t) : ∃ w : RibbonWord s t, w.Realizes G.isotopyClass := by
    obtain ⟨H,A,d,eq⟩ := slice G
    exact ⟨_,H,A,d,eq,.refl d.readWord⟩
  have gauss := kirbySum_eq_gauss_mul_of_meridian_sum F h.components p q (by
    intro c
    obtain ⟨W⟩ := window c
    obtain ⟨l,hl⟩ := word W.left
    obtain ⟨r,hr⟩ := word W.right
    obtain ⟨b,hb⟩ := word W.below
    obtain ⟨a,ha⟩ := word W.above
    exact sum_colorDim_value_of_meridianBlock F complete (p c) (fun i ↦ q (Fin.cons i c ∘ h.components.symm))
      l r b a (W.straight.realizes_withExterior hl hr hb ha (realizes_id _))
      (fun i ↦ (W.turned i).realizes_withExterior hl hr hb ha (W.realizes_meridian i)))
  unfold normalizedKirbySum
  rw [gauss,h.signature_eq_add_one,← mul_assoc]
  exact congrArg (· * kirbySum F.toTuraevColors p)
    (F.normalization_mul_framedUnknotSum rank .positive P.link.signature m D Δ hD hΔ).symm

end Turaev94.KirbyCalculus
