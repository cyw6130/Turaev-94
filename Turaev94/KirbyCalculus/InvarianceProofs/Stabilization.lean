/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.JuxtapositionValue
public import Turaev94.KirbyCalculus.InvarianceProofs.KirbyCircleWord
public import Turaev94.KirbyCalculus.InvarianceProofs.Normalization

/-!
# The normalized surgery sum on a split circle presentation

The first component of a stabilization carries the independent color of the
inserted circle. Splitting off its assignment gives the Gauss sum of II.1.6.
The signature formula then cancels this factor for either framing.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [Fintype I]

/-- Summing the trace of a split signed twist over its independent color
introduces both factors of the dimension in the framed unknot sum. -/
theorem kirbySum_eq_framedUnknotSum_mul (F : TuraevColors K C I)
    {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m + 1)} (s : KirbySign)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin (m + 1) → I) → ColoredSurgeryProjection Q (F.obj ∘ c))
    (h : ∀ (i : I) (c : Fin m → I), (q (Fin.cons i c)).value F =
      (((F.twistUnit i ^ s.framing : Kˣ) : K) * F.colorDim i) * (p c).value F) :
    kirbySum F q = F.framedUnknotSum s.framing * kirbySum F p := by
  classical
  let term (c : Fin (m + 1) → I) := (∏ j, F.colorDim (c j)) * (q c).value F
  change ∑ c, term c = _
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ I).sum_comp term, Fintype.sum_prod_type]
  change ∑ i, ∑ c, term (Fin.cons i c) = _
  unfold term TuraevColors.framedUnknotSum kirbySum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fin.prod_univ_succ, h, Fin.cons_zero]
  simp only [Fin.cons_succ]
  ring

/-- On representatives displayed as the juxtaposition with the signed circle
word, the normalized evaluation is unchanged by the separated move. -/
theorem normalized_kirbySum_eq_of_isJuxtaposition [DecidableEq I] (F : ModularCategory K C I)
    (rank : F.RankChoice) (D Δ : Kˣ) (hD : D.val = rank.D) (hΔ : Δ.val = F.anomaly)
    (tensor : ∀ (u v : List (SignedColor C)) (f : RibbonWord [] []) (h : RibbonWord u v)
      (G : ColoredRibbonSurface C [] []) (H : ColoredRibbonSurface C u v)
      (g : RibbonGraphHom C ([] ++ u) ([] ++ v)),
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
        ((f.tensor h).Realizes g ↔ ∃ J : ColoredRibbonSurface C ([] ++ u) ([] ++ v),
          IsJuxtaposition G H J ∧ J.isotopyClass = g))
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord)
    {m : ℕ} (P : SurgeryPair C m) (disk : P.SeparatedDisk) (s : KirbySign)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin (m + 1) → I) → ColoredSurgeryProjection (P.insertKirbyCircle disk s) (F.obj ∘ c))
    (split : ∀ (i : I) (c : Fin m → I), ∃ G J : ColoredRibbonSurface C [] [],
      (s.circleWord (F.obj i)).Realizes G.isotopyClass ∧ IsJuxtaposition G (p c).whole J ∧
      J.isotopyClass = (q (Fin.cons i c)).whole.isotopyClass) :
    let Q := P.insertKirbyCircle disk s
    ((Δ ^ Q.link.signature * D ^ (-Q.link.signature - ((m+1 : ℕ) : ℤ) - 1) : Kˣ) : K) *
      kirbySum F.toTuraevColors q =
    ((Δ ^ P.link.signature * D ^ (-P.link.signature - (m : ℤ) - 1) : Kˣ) : K) *
      kirbySum F.toTuraevColors p := by
  dsimp only
  rw [kirbySum_eq_framedUnknotSum_mul F.toTuraevColors s p q (fun i c ↦ ?_), ← mul_assoc,
    F.normalization_insertKirbyCircle rank P disk s D Δ hD hΔ]
  obtain ⟨G, J, hw, hj, hq⟩ := split i c
  exact value_eq_mul_of_isJuxtaposition F.toTuraevColors tensor complete (p c) (q _)
    hw hj hq (s.evalWord_circleWord_obj F.toTuraevColors i)

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
