/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainContact
public import Turaev94.RibbonGraphs.CategoryProofs.ChainEnds
public import Turaev94.RibbonGraphs.CategoryProofs.ChainPatch

/-!
# Injectivity of the assembled chart up to the angular cut

The ordering translates exact contact between two distinct pieces into equality
of global parameters, with a single additional identification on a closed chain.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.ChainPieces

open Set CategoryTheory MonoidalCategory StripChain
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)} {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
variable (P : ChainPieces G H) {A : JoinedBand G.surface H.surface}
  {n : ℕ} (hn : 0 < n) (e : Fin n ≃ A.Pieces G H)
  (order : ∀ i j, StackBand.Step G H (e i).val (e j).val ↔ Next (A.IsClosed G.surface H.surface) i j)
  {F : ℤ → ℝ × ℝ → Space} (h : Compatible F) (charts : ∀ i : Fin n, F i.val = (P.band (e i).val).param)

include hn order in
private theorem time_of_contact (i j : Fin n) (p q : ℝ × ℝ)
    (step : StackBand.Step G H (e i).val (e j).val)
    (hi : (n:ℝ)*p.2-i.val = 1) (hj : (n:ℝ)*q.2-j.val = 0) :
    p.2 = q.2 ∨ A.IsClosed G.surface H.surface ∧ p.2 = 1 ∧ q.2 = 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain h|⟨hc,hl,hz⟩ := (order i j).mp step
  · have he : (j.val:ℝ) = i.val+1 := by exact_mod_cast h
    exact Or.inl ((mul_right_inj' hn'.ne').mp (by linarith))
  · have hl' : (i.val:ℝ)+1 = n := by exact_mod_cast hl
    have hz' : (j.val:ℝ) = 0 := by exact_mod_cast hz
    refine Or.inr ⟨hc,(mul_right_inj' hn'.ne').mp ?_,(mul_right_inj' hn'.ne').mp ?_⟩ <;> linarith

include hn order h charts in
theorem unitParam_identifications {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (he : unitParam n F p = unitParam n F q) :
    p.1 = q.1 ∧ (p.2 = q.2 ∨ A.IsClosed G.surface H.surface ∧
      (p.2 = 1 ∧ q.2 = 0 ∨ q.2 = 1 ∧ p.2 = 0)) := by
  obtain ⟨i,hi⟩ := exists_strip hn hp.2
  obtain ⟨j,hj⟩ := exists_strip hn hq.2
  rw [unitParam_apply h i p hi,unitParam_apply h j q hj,charts,charts] at he
  by_cases hij : i = j
  · subst j
    obtain ⟨hw,ht⟩ := Prod.mk.inj ((P.band (e i).val).embedding (show (p.1,n*p.2-i.val) ∈ unitSquare from ⟨hp.1,hi⟩)
      (show (q.1,n*q.2-i.val) ∈ unitSquare from ⟨hq.1,hj⟩) he)
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact ⟨hw,Or.inl ((mul_right_inj' hn').mp (sub_left_inj.mp ht))⟩
  · have hne : (e i).val ≠ (e j).val := fun hv ↦ hij (e.injective (Subtype.ext hv))
    obtain ⟨hs,ht,hu,hw⟩|⟨hs,ht,hu,hw⟩ := P.contact (p := (p.1,n*p.2-i.val)) (q := (q.1,n*q.2-j.val)) hne ⟨hp.1,hi⟩ ⟨hq.1,hj⟩ he
    · obtain eq|⟨hc,h₁,h₀⟩ := time_of_contact hn e order i j p q hs ht hu
      · exact ⟨hw,Or.inl eq⟩
      · exact ⟨hw,Or.inr ⟨hc,Or.inl ⟨h₁,h₀⟩⟩⟩
    · obtain eq|⟨hc,h₁,h₀⟩ := time_of_contact hn e order j i q p hs ht hu
      · exact ⟨hw.symm,Or.inl eq.symm⟩
      · exact ⟨hw.symm,Or.inr ⟨hc,Or.inr ⟨h₁,h₀⟩⟩⟩

end Turaev94.RibbonGraphs.ChainPieces
