/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation

/-!
# Descent of the normalized Kirby sum

Once the sum is independent of its drawings, checking one pair of drawings
per elementary move suffices for invariance under a finite sequence of
moves and their inverses. The surgery formula then determines the invariant
on every geometric pair, including pairs that admit several drawings.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [Fintype I] (F : TuraevColors K C I)

/-- The normalization in II.(2.2.a) for a family of drawings of a fixed pair. -/
noncomputable def normalizedKirbySum (D Δ : Kˣ) {m : ℕ} {P : SurgeryPair C m}
    (d : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c)) : K :=
  ((Δ ^ P.link.signature * D ^ (-P.link.signature - (m : ℤ) - 1) : Kˣ) : K) * kirbySum F d

/-- A single witness on each side of each elementary Kirby move suffices
once the signature and the unnormalized sum descend to unoriented presentations. -/
theorem existsUnique_normalizedKirbySum_of_move_witnesses (D Δ : Kˣ)
    (draw : ∀ (m : ℕ) (P : SurgeryPair C m) (c : Fin m → I),
      Nonempty (ColoredSurgeryProjection P (F.obj ∘ c)))
    (signature : ∀ (m : ℕ) (P Q : SurgeryPair C m), SameUnorientedPresentation P Q →
      P.link.signature = Q.link.signature)
    (same : ∀ (m : ℕ) (P Q : SurgeryPair C m), SameUnorientedPresentation P Q →
      ∀ (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
        (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)), kirbySum F p = kirbySum F q)
    (move : ∀ {m n} {P : SurgeryPair C m} {Q : SurgeryPair C n}, KirbyMove ⟨m,P⟩ ⟨n,Q⟩ →
      ∃ (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
        (q : (c : Fin n → I) → ColoredSurgeryProjection Q (F.obj ∘ c)),
        normalizedKirbySum F D Δ p = normalizedKirbySum F D Δ q) :
    ∃! tau : (Σ m, SurgeryPair C m) → K,
      (∀ (m : ℕ) (P : SurgeryPair C m)
        (d : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c)),
        tau ⟨m,P⟩ = normalizedKirbySum F D Δ d) ∧
      (∀ m (P Q : SurgeryPair C m), SameUnorientedPresentation P Q → tau ⟨m,P⟩ = tau ⟨m,Q⟩) ∧
      ∀ P Q, KirbyEquivalent P Q → tau P = tau Q := by
  let d (m : ℕ) (P : SurgeryPair C m) (c : Fin m → I) := (draw m P c).some
  let tau (p : Σ m, SurgeryPair C m) := normalizedKirbySum F D Δ (d p.1 p.2)
  have pres {m} (P Q : SurgeryPair C m) (h : SameUnorientedPresentation P Q)
      (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
      tau ⟨m,P⟩ = normalizedKirbySum F D Δ q := by
    change normalizedKirbySum F D Δ (d m P) = _
    unfold normalizedKirbySum
    rw [signature _ _ _ h, same _ _ _ h (d m P) q]
  have formula m (P : SurgeryPair C m) := pres P P (.refl P)
  refine ⟨tau,⟨formula,fun m P Q h ↦ pres P Q h (d m Q),?_⟩,?_⟩
  · intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨m,P⟩ := x
      obtain ⟨n,Q⟩ := y
      obtain ⟨p,q,he⟩ := move h
      exact (formula m P p).trans (he.trans (formula n Q q).symm)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  · rintro f ⟨hf,_⟩
    funext ⟨m,P⟩
    exact hf m P (d m P)

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
