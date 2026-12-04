/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.Descent
public import Turaev94.KirbyCalculus.InvarianceProofs.Normalization
import Turaev94.KirbyCalculus.MovesProofs.StabilizationProjection
import Turaev94.KirbyCalculus.InvarianceProofs.Stabilization
import Turaev94.Providers.RibbonWordEvaluation

/-!
# Unrestricted stabilization invariance

Summing over the independent color of the new annulus gives the signed
unknot sum. The signature shift cancels this factor. Drawing independence
on the stabilized pair then permits every family of after-move projections.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] (F : TuraevColors K C I)

private theorem evalWord_tensor_scalar {m : ℕ} {P : SurgeryPair C m} {b : Fin m → C}
    (p : ColoredSurgeryProjection P b) {w : RibbonWord ([] : List (SignedColor C)) []}
    {a : K} (ha : End.of (evalWord w) = algebraMap K (End (𝟙_ C)) a) :
    End.of (evalWord (w.tensor p.sliced.readWord)) = algebraMap K (End (𝟙_ C)) (a * p.value F) := by
  have left : evalWord w = a • 𝟙 (𝟙_ C) := congrArg End.asHom ha
  have right : evalWord p.sliced.readWord = p.value F • 𝟙 (𝟙_ C) :=
    congrArg End.asHom (p.algebraMap_value F).symm
  apply End.ext
  change (boundaryAppendIso [] []).hom ≫ (evalWord w ⊗ₘ evalWord p.sliced.readWord) ≫
    (boundaryAppendIso [] []).inv = (a * p.value F) • 𝟙 (𝟙_ C)
  rw [left, right]
  change (λ_ (𝟙_ C)).inv ≫ ((a • 𝟙 (𝟙_ C)) ⊗ₘ (p.value F • 𝟙 (𝟙_ C))) ≫
    (λ_ (𝟙_ C)).hom = _
  rw [tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.inv_hom_id, smul_smul, mul_comm (p.value F) a]

/-- For every before-move drawing family the constructed after-move family
has the expected signed Gauss factor. -/
theorem exists_kirbySum_insertKirbyCircle [Fintype I] {m : ℕ} {P : SurgeryPair C m}
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c)) (disk : P.SeparatedDisk) (s : KirbySign) :
    ∃ q : (c : Fin (m+1) → I) → ColoredSurgeryProjection (P.insertKirbyCircle disk s) (F.obj ∘ c),
      kirbySum F q = F.framedUnknotSum s.framing * kirbySum F p := by
  have draw (c : Fin (m+1) → I) : ∃ q : ColoredSurgeryProjection (P.insertKirbyCircle disk s) (F.obj ∘ c),
      WordEquiv true q.sliced.readWord ((s.curledCircleWord (F.obj (c 0))).tensor (p (Fin.tail c)).sliced.readWord) := by
    have h := exists_projection_insertKirbyCircle (color := Fin.tail (F.obj ∘ c))
      (p (Fin.tail c)) disk s ((F.obj ∘ c) 0)
    have castWord {b b' : Fin (m+1) → C} (eq : b = b') (w : RibbonWord ([] : List (SignedColor C)) [])
        (q : ColoredSurgeryProjection (P.insertKirbyCircle disk s) b) (hw : WordEquiv true q.sliced.readWord w) :
        ∃ q' : ColoredSurgeryProjection (P.insertKirbyCircle disk s) b', WordEquiv true q'.sliced.readWord w := by
      cases eq
      exact ⟨q,hw⟩
    obtain ⟨q,word⟩ := h
    exact castWord (Fin.cons_self_tail (F.obj ∘ c)) _ q word
  choose q hq using draw
  refine ⟨q,kirbySum_eq_framedUnknotSum_mul F s p q (fun i c ↦ ?_)⟩
  have hw := hq (Fin.cons i c)
  simp only [Fin.cons_zero] at hw
  apply F.unitSchur.injective
  rw [algebraMap_value]
  exact (congrArg End.of (Providers.RibbonWordEvaluation.result hw)).trans
    (evalWord_tensor_scalar F (p c) ((congrArg End.of (s.evalWord_curledCircleWord (F.obj i))).trans
      (s.evalWord_circleWord_obj F i)))

/-- Inserting either signed Kirby circle preserves the normalized surgery sum
for all drawing families on both sides of the move. -/
theorem normalizedKirbySum_insertKirbyCircle [Fintype I] [DecidableEq I] (F : ModularCategory K C I)
    (rank : F.RankChoice) (D Δ : Kˣ) (hD : D.val = rank.D) (hΔ : Δ.val = F.anomaly)
    (hunoriented : ∀ m (P Q : SurgeryPair C m), SameUnorientedPresentation P Q →
      ∀ (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
        (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)),
        kirbySum F.toTuraevColors p = kirbySum F.toTuraevColors q)
    {m : ℕ} {P : SurgeryPair C m} (disk : P.SeparatedDisk) (s : KirbySign)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin (m+1) → I) → ColoredSurgeryProjection (P.insertKirbyCircle disk s) (F.obj ∘ c)) :
    normalizedKirbySum F.toTuraevColors D Δ p = normalizedKirbySum F.toTuraevColors D Δ q := by
  obtain ⟨q',factor⟩ := exists_kirbySum_insertKirbyCircle F.toTuraevColors p disk s
  unfold normalizedKirbySum
  rw [hunoriented _ _ _ (.refl _) q q',factor,← mul_assoc,
    F.normalization_insertKirbyCircle rank P disk s D Δ hD hΔ]

/-- Any evaluation satisfying the surgery formula on all drawings takes the
same value before and after signed stabilization. A drawing of the original
pair supplies the only existence input. -/
theorem tau_insertKirbyCircle [Fintype I] [DecidableEq I] (F : ModularCategory K C I)
    (rank : F.RankChoice) (D Δ : Kˣ) (hD : D.val = rank.D) (hΔ : Δ.val = F.anomaly)
    (tau : (Σ n, SurgeryPair C n) → K)
    (formula : ∀ n (A : SurgeryPair C n) (d : (c : Fin n → I) → ColoredSurgeryProjection A (F.obj ∘ c)),
      tau ⟨n,A⟩ = normalizedKirbySum F.toTuraevColors D Δ d)
    {m : ℕ} {P : SurgeryPair C m}
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (disk : P.SeparatedDisk) (s : KirbySign) :
    tau ⟨m,P⟩ = tau ⟨m+1,P.insertKirbyCircle disk s⟩ := by
  obtain ⟨q,eq⟩ := exists_kirbySum_insertKirbyCircle F.toTuraevColors p disk s
  rw [formula _ _ p,formula _ _ q]
  unfold normalizedKirbySum
  rw [eq,← mul_assoc,F.normalization_insertKirbyCircle rank P disk s D Δ hD hΔ]

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
