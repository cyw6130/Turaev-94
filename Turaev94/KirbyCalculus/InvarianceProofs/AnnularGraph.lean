/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnularSurface
public import Turaev94.KirbyCalculus.Presentations

/-!
# The colored closed graph of a blackboard annulus

A single annulus in the open slab, with its chosen direction and color, has
no bands, coupons or ports. Its positive blackboard Jacobian gives a common
transverse orientation toward the viewer.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Annulus

open CategoryTheory Set

noncomputable section

def pieces (A : Annulus) : RibbonPieces where
  bands := 0
  annuli := 1
  coupons := 0
  band := Fin.elim0
  annulus _ := A
  coupon := Fin.elim0

@[simp] theorem pieces_support (A : Annulus) : A.pieces.support = A.support := by
  simp [RibbonPieces.support, pieces]
  exact iUnion_const (ι := Fin 1) _

private theorem exists_height_margin (A : Annulus)
    (hs : ∀ p ∈ A.support, p.2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ p ∈ A.support, δ < p.2.2 ∧ p.2.2 < 1 - δ := by
  have ne : A.support.Nonempty := ⟨A.param (0,0),(0,0),by norm_num [unitSquare],rfl⟩
  have cont : ContinuousOn (fun p : Space ↦ p.2.2) A.support := continuous_snd.snd.continuousOn
  obtain ⟨a,ha,lo⟩ := A.isCompact_support.exists_isMinOn ne cont
  obtain ⟨b,hb,hi⟩ := A.isCompact_support.exists_isMaxOn ne cont
  let δ := min (1 / 4) (min (a.2.2 / 2) ((1 - b.2.2) / 2))
  have d₀ := min_le_left (1 / 4 : ℝ) (min (a.2.2 / 2) ((1 - b.2.2) / 2))
  have d₁ : δ ≤ a.2.2 / 2 := (min_le_right ..).trans (min_le_left ..)
  have d₂ : δ ≤ (1 - b.2.2) / 2 := (min_le_right ..).trans (min_le_right ..)
  have az := (hs a ha).1
  have bz := (hs b hb).2
  refine ⟨δ,by dsimp [δ]; positivity,by dsimp [δ]; linarith,fun p hp ↦ ?_⟩
  exact ⟨by linarith [show a.2.2 ≤ p.2.2 from lo hp],
    by linarith [show p.2.2 ≤ b.2.2 from hi hp]⟩

/-- The closed ribbon surface consisting of this one annulus. -/
def singleSurface (A : Annulus) (hbb : A.IsBlackboard)
    (hs : ∀ p ∈ A.support, p.2.2 ∈ Ioo (0 : ℝ) 1) : RibbonSurface 0 0 where
  toRibbonPieces := A.pieces
  arity := Fin.elim0
  ends := (verticalSurface fun i : Fin 0 ↦ i.elim0).ends
  interval q := q.elim0
  ordered q := q.elim0
  base_eq b := b.elim0
  disjoint_bands b := b.elim0
  disjoint_annuli i j h := (h (Subsingleton.elim (α := Fin 1) i j)).elim
  disjoint_coupons q := q.elim0
  band_annulus b := b.elim0
  coupon_annulus q := q.elim0
  band_coupon b := b.elim0
  in_slab p hp := Ioo_subset_Icc_self (hs p (A.pieces_support ▸ hp))
  smooth_seams p hp := by
    rw [pieces_support] at hp ⊢
    exact A.exists_regular_level_of_isBlackboard hbb hp
  orientation := by
    refine ⟨fun _ ↦ (0,-1,0),continuousOn_const,fun b ↦ b.elim0,fun _ u hu ↦ ?_,
      fun q ↦ q.elim0,fun p hp hz ↦ ?_⟩
    · simpa [orientedVolume,pictureArea,picture,pieces] using hbb u hu
    · obtain ⟨lo,hi⟩ := hs p (A.pieces_support ▸ hp)
      exact (hz.elim lo.ne' hi.ne).elim
  collars := by
    obtain ⟨δ,hδ,hd,hm⟩ := A.exists_height_margin hs
    rw [pieces_support]
    exact ⟨δ,hδ,hd,fun p hz ↦ ⟨fun hp ↦ ((hm p hp).1.not_ge hz.2).elim,fun ⟨i,_⟩ ↦ i.elim0⟩,
      fun p hz ↦ ⟨fun hp ↦ ((hm p hp).2.not_ge hz.1).elim,fun ⟨i,_⟩ ↦ i.elim0⟩⟩

/-- A one-annulus colored graph in the slab. -/
def singleGraph {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    (A : Annulus) (hbb : A.IsBlackboard) (hs : ∀ p ∈ A.support, p.2.2 ∈ Ioo (0 : ℝ) 1)
    (X : C) : ColoredRibbonSurface C [] [] where
  surface := A.singleSurface hbb hs
  annulusColor _ := X
  bandColor := Fin.elim0
  input_colors i := i.elim0
  output_colors i := i.elim0
  couponColor q := q.elim0

end
end Turaev94.RibbonGraphs.Annulus
