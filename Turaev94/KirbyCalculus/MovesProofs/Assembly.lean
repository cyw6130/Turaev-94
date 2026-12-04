/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.Descent
public import Turaev94.KirbyCalculus.MovesProofs.LinkingCongruences
public import Turaev94.KirbyCalculus.MovesProofs.MeridianDrawings
public import Turaev94.KirbyCalculus.MovesProofs.SlideColors
import Turaev94.KirbyCalculus.MovesProofs.Stabilization
import Turaev94.KirbyCalculus.MovesProofs.DiagramIsotopySignature
import Turaev94.KirbyCalculus.MovesProofs.DiagramIsotopyValue
import Turaev94.KirbyCalculus.InvarianceProofs.OrientedCrossings
import Turaev94.KirbyCalculus.MovesProofs.MixedCrossings
import Turaev94.KirbyCalculus.MovesProofs.Signature

/-!
# The surgery formula under diagram isotopy and changes of orientation

Independent reversals of component directions act on the surgery form by
diagonal signs. After permuting the labels this is a congruence, so the
signature factor descends along with the unnormalized Kirby sum. Ambient
transport of a drawing gives the corresponding result for diagram isotopies. The two remaining elementary move conditions are
the unnormalized Gauss factor and the unnormalized slide equality.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory Matrix TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m}

/-- Changing the parametrizations and labels of an unoriented surgery link
preserves its signature, including when its linking matrix is singular. -/
theorem SameUnorientedPresentation.signature_eq (h : SameUnorientedPresentation P Q) :
    P.link.signature = Q.link.signature := by
  obtain ⟨e,rev,frame,cross⟩ := h.exists_crossing_signs
  let s (i : Fin m) : ℝ := if rev i then -1 else 1
  have inv : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    cases h : rev i <;> simp [s,h]
  apply P.link.signature_eq_of_reindexed_congruence Q.link e (diagonal s)
    (isUnit_iff_exists.mpr ⟨_,inv,inv⟩)
  ext i j
  simp only [submatrix_apply,map_apply,diagonal_transpose,mul_diagonal,diagonal_mul]
  by_cases hij : i = j
  · subst j
    simp only [FramedLinkDiagram.linkingMatrix_diag,(frame i).1]
    cases hi : rev i <;> simp [s,hi]
  · rw [P.link.linkingMatrix_eq_overcrossingSum hij,
      Q.link.linkingMatrix_eq_overcrossingSum (e.injective.ne hij),cross i j]
    cases hi : rev i <;> cases hj : rev j <;> simp [s,hi,hj]

namespace ColoredSurgeryProjection

variable {K I : Type*} [CommRing K] [Fintype I] [BraidedCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- Drawing independence for the unnormalized sum gives drawing independence
for the normalized formula on the same unoriented presentation. -/
theorem normalizedKirbySum_eq_of_sameUnorientedPresentation (F : TuraevColors K C I) (D Δ : Kˣ)
    (hunoriented : ∀ n (A B : SurgeryPair C n), SameUnorientedPresentation A B →
      ∀ (a : (c : Fin n → I) → ColoredSurgeryProjection A (F.obj ∘ c))
        (b : (c : Fin n → I) → ColoredSurgeryProjection B (F.obj ∘ c)), kirbySum F a = kirbySum F b)
    (h : SameUnorientedPresentation P Q)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    normalizedKirbySum F D Δ p = normalizedKirbySum F D Δ q := by
  unfold normalizedKirbySum
  rw [h.signature_eq,hunoriented _ _ _ h p q]

/-- An arbitrary diagram isotopy preserves the normalized surgery formula
on all choices of before and after projections. -/
theorem normalizedKirbySum_eq_of_diagramIsotopy (F : TuraevColors K C I) (D Δ : Kˣ)
    (hunoriented : ∀ n (A B : SurgeryPair C n), SameUnorientedPresentation A B →
      ∀ (a : (c : Fin n → I) → ColoredSurgeryProjection A (F.obj ∘ c))
        (b : (c : Fin n → I) → ColoredSurgeryProjection B (F.obj ∘ c)), kirbySum F a = kirbySum F b)
    (J : DiagramIsotopy P Q)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    normalizedKirbySum F D Δ p = normalizedKirbySum F D Δ q := by
  obtain ⟨p',eq⟩ := exists_kirbySum_eq_of_diagramIsotopy J F q
  unfold normalizedKirbySum
  rw [J.signature_eq,hunoriented _ _ _ (.refl _) p p',eq]


/-- With drawings for every coloring and independence of unoriented
presentation, invariance under the entire generated equivalence is equivalent
to one unnormalized scalar identity for each cylinder and each slide. One
choice of drawings on either side suffices. -/
theorem existsUnique_invariant_iff_local_sums [DecidableEq I] (F : ModularCategory K C I)
    (rank : F.RankChoice) (D Δ : Kˣ) (hD : D.val = rank.D) (hΔ : Δ.val = F.anomaly)
    (hexists : ∀ n (A : SurgeryPair C n) (c : Fin n → I), Nonempty (ColoredSurgeryProjection A (F.obj ∘ c)))
    (hunoriented : ∀ n (A B : SurgeryPair C n), SameUnorientedPresentation A B →
      ∀ (a : (c : Fin n → I) → ColoredSurgeryProjection A (F.obj ∘ c))
        (b : (c : Fin n → I) → ColoredSurgeryProjection B (F.obj ∘ c)),
        kirbySum F.toTuraevColors a = kirbySum F.toTuraevColors b) :
    let drawings {n} (A : SurgeryPair C n) := (c : Fin n → I) → ColoredSurgeryProjection A (F.obj ∘ c)
    (∃! tau : (Σ n, SurgeryPair C n) → K,
      (∀ n (A : SurgeryPair C n) (a : drawings A), tau ⟨n,A⟩ = normalizedKirbySum F.toTuraevColors D Δ a) ∧
      (∀ n (A B : SurgeryPair C n), SameUnorientedPresentation A B → tau ⟨n,A⟩ = tau ⟨n,B⟩) ∧
      ∀ A B, KirbyEquivalent A B → tau A = tau B) ↔
    (∀ {n} {A : SurgeryPair C n} {B : SurgeryPair C (n+1)}, FennRourkeInsertion A B →
      ∃ (a : drawings A) (b : drawings B),
        kirbySum F.toTuraevColors b = F.framedUnknotSum 1 * kirbySum F.toTuraevColors a) ∧
    (∀ {n} {A B : SurgeryPair C n}, HandleSlide A B → ∃ (a : drawings A) (b : drawings B),
        kirbySum F.toTuraevColors a = kirbySum F.toTuraevColors b) := by
  let draw {n} (A : SurgeryPair C n) (c : Fin n → I) := (hexists n A c).some
  let weight (σ : ℤ) (n : ℕ) := Δ^σ * D^(-σ-(n:ℤ)-1)
  have fr {n} {A : SurgeryPair C n} {B : SurgeryPair C (n+1)} (h : FennRourkeInsertion A B)
      (a : (c : Fin n → I) → ColoredSurgeryProjection A (F.obj ∘ c))
      (b : (c : Fin (n+1) → I) → ColoredSurgeryProjection B (F.obj ∘ c)) :
      normalizedKirbySum F.toTuraevColors D Δ a = normalizedKirbySum F.toTuraevColors D Δ b ↔
      kirbySum F.toTuraevColors b = F.framedUnknotSum 1 * kirbySum F.toTuraevColors a := by
    unfold normalizedKirbySum
    rw [h.signature_eq_add_one]
    have scale := F.normalization_mul_framedUnknotSum rank .positive A.link.signature n D Δ hD hΔ
    change (weight (A.link.signature+1) (n+1) : K) * F.framedUnknotSum 1 = (weight A.link.signature n : K) at scale
    change (weight A.link.signature n : K) * _ = (weight (A.link.signature+1) (n+1) : K) * _ ↔ _
    rw [← scale,mul_assoc,(weight _ _).isUnit.mul_right_inj]
    exact eq_comm
  have slide {n} {A B : SurgeryPair C n} (h : HandleSlide A B)
      (a : (c : Fin n → I) → ColoredSurgeryProjection A (F.obj ∘ c))
      (b : (c : Fin n → I) → ColoredSurgeryProjection B (F.obj ∘ c)) :
      normalizedKirbySum F.toTuraevColors D Δ a = normalizedKirbySum F.toTuraevColors D Δ b ↔
      kirbySum F.toTuraevColors a = kirbySum F.toTuraevColors b := by
    unfold normalizedKirbySum
    rw [h.signature_eq]
    exact (weight B.link.signature n).isUnit.mul_right_inj
  constructor
  · rintro ⟨tau,⟨formula,_,inv⟩,_⟩
    have single {n k} {A : SurgeryPair C n} {B : SurgeryPair C k} (h : KirbyMove ⟨n,A⟩ ⟨k,B⟩) :=
      (formula n A (draw A)).symm.trans ((inv _ _ (.rel _ _ h)).trans (formula k B (draw B)))
    exact ⟨fun {_ A B} h ↦ ⟨draw A,draw B,(fr h _ _).mp (single (.fennRourke h))⟩,
      fun {_ A B} h ↦ ⟨draw A,draw B,(slide h _ _).mp (single (.slide h))⟩⟩
  · rintro ⟨fenn,handle⟩
    apply existsUnique_normalizedKirbySum_of_move_witnesses F.toTuraevColors D Δ hexists
      (fun _ _ _ h ↦ h.signature_eq) hunoriented
    intro n k A B h
    cases h with
    | isotopy h => exact ⟨draw _,draw _,normalizedKirbySum_eq_of_diagramIsotopy _ D Δ hunoriented h _ _⟩
    | separated A disk s =>
      exact ⟨draw _,draw _,normalizedKirbySum_insertKirbyCircle F rank D Δ hD hΔ hunoriented disk s _ _⟩
    | fennRourke h =>
      obtain ⟨a,b,eq⟩ := fenn h
      exact ⟨a,b,(fr h a b).mpr eq⟩
    | slide h =>
      obtain ⟨a,b,eq⟩ := handle h
      exact ⟨a,b,(slide h a b).mpr eq⟩

end ColoredSurgeryProjection
end Turaev94.KirbyCalculus
