/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.RibbonFamilies

/-!
# Ribbon families of a vertical stack

The oriented family of each color is the union of the two compressed
families. The same formula holds for distinguished sides, including the
directed boundary of each annulus created by a closing seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t : List (SignedColor C)} {G : ColoredRibbonSurface C r s}
    {H : ColoredRibbonSurface C s t} {L : ColoredRibbonSurface C r t}

namespace StackedRepresentative

private theorem exists_piece_iff (K : StackedRepresentative G H L)
    (out : RibbonIndex L.surface.toRibbonPieces → Prop)
    (lo : RibbonIndex G.surface.toRibbonPieces → Prop) (up : RibbonIndex H.surface.toRibbonPieces → Prop)
    (band : ∀ A, out (.inl (K.bands A)) ↔ ∃ b, joinedComponent _ _ b = A.val ∧
      Sum.elim (lo ∘ Sum.inl) (up ∘ Sum.inl) b)
    (closed : ∀ A, out (.inr (K.annuli (.inr A))) ↔ ∃ b, joinedComponent _ _ b = A.val ∧
      Sum.elim (lo ∘ Sum.inl) (up ∘ Sum.inl) b)
    (lower : ∀ i, out (.inr (K.annuli (.inl (.inl i)))) ↔ lo (.inr i))
    (upper : ∀ i, out (.inr (K.annuli (.inl (.inr i)))) ↔ up (.inr i)) :
    (∃ i, out i) ↔ (∃ i, lo i) ∨ ∃ i, up i := by
  have classify (b : StackBand G.surface H.surface) (hb : Sum.elim (lo ∘ Sum.inl) (up ∘ Sum.inl) b) :
      ∃ i, out i := by
    let A := joinedComponent G.surface H.surface b
    by_cases h : A.IsClosed _ _
    · exact ⟨_,(closed ⟨A,h⟩).mpr ⟨b,rfl,hb⟩⟩
    · exact ⟨_,(band ⟨A,h⟩).mpr ⟨b,rfl,hb⟩⟩
  have original (b : StackBand G.surface H.surface) (hb : Sum.elim (lo ∘ Sum.inl) (up ∘ Sum.inl) b) :
      (∃ i, lo i) ∨ ∃ i, up i := by
    cases b with | inl b => exact Or.inl ⟨_,hb⟩ | inr b => exact Or.inr ⟨_,hb⟩
  constructor
  · rintro ⟨i|i,hi⟩
    · obtain ⟨A,rfl⟩ := K.bands.surjective i
      obtain ⟨b,_,h⟩ := (band A).mp hi
      exact original b h
    · obtain ⟨((i|i)|A),rfl⟩ := K.annuli.surjective i
      · exact Or.inl ⟨_,(lower i).mp hi⟩
      · exact Or.inr ⟨_,(upper i).mp hi⟩
      · obtain ⟨b,_,h⟩ := (closed A).mp hi
        exact original b h
  · rintro (⟨i|i,h⟩|⟨i|i,h⟩)
    · exact classify (.inl i) h
    · exact ⟨_,(lower i).mpr h⟩
    · exact classify (.inr i) h
    · exact ⟨_,(upper i).mpr h⟩

private theorem compressed_oriented {r s : List (SignedColor C)} (G : ColoredRibbonSurface C r s)
    (V : C) (p : Space × Space) (a : ℝ) :
    p ∈ compressTangent a '' G.orientedRibbons V ↔ ∃ i, G.ribbonColor i = V ∧
      p ∈ compressTangent a '' (G.surface.ribbonPatch i).orientedSupport := by
  constructor
  · rintro ⟨x,⟨i,hi,hx⟩,rfl⟩
    exact ⟨i,hi,mem_image_of_mem _ hx⟩
  · rintro ⟨i,hi,x,hx,rfl⟩
    exact ⟨x,⟨i,hi,hx⟩,rfl⟩

/-- Stacking is disjoint union followed by height compression on the oriented family of a color. -/
theorem orientedRibbons_eq (K : StackedRepresentative G H L) (V : C) :
    L.orientedRibbons V = compressTangent 0 '' G.orientedRibbons V ∪ compressTangent (1/2) '' H.orientedRibbons V := by
  ext p
  rw [mem_union,compressed_oriented,compressed_oriented]
  let lo (i : RibbonIndex G.surface.toRibbonPieces) := G.ribbonColor i = V ∧
    p ∈ compressTangent 0 '' (G.surface.ribbonPatch i).orientedSupport
  let up (i : RibbonIndex H.surface.toRibbonPieces) := H.ribbonColor i = V ∧
    p ∈ compressTangent (1/2) '' (H.surface.ribbonPatch i).orientedSupport
  have joined (A : JoinedBand G.surface H.surface) (W : C) (col : carriesColor G H A W) :
      W = V ∧ p ∈ joinedOrientation G H A ↔ ∃ b, joinedComponent _ _ b = A ∧ Sum.elim (lo ∘ Sum.inl) (up ∘ Sum.inl) b := by
    constructor
    · rintro ⟨he,hp⟩
      obtain ⟨⟨b,hb⟩,h⟩ := mem_iUnion.mp hp
      refine ⟨b,hb,?_⟩
      cases b <;> exact ⟨(col _ hb).trans he,h⟩
    · rintro ⟨b,hb,h⟩
      cases b <;> exact ⟨(col _ hb).symm.trans h.1,mem_iUnion.mpr ⟨⟨_,hb⟩,h.2⟩⟩
  apply exists_piece_iff K (fun i ↦ L.ribbonColor i = V ∧ p ∈ (L.surface.ribbonPatch i).orientedSupport) lo up
  · intro A
    change L.bandColor _ = _ ∧ p ∈ (L.surface.band _).orientedSupport ↔ _
    rw [K.band_orientation]
    exact joined _ _ (K.band_color A)
  · intro A
    change L.annulusColor _ = _ ∧ p ∈ (L.surface.annulus _).orientedSupport ↔ _
    rw [K.joined_annulus_orientation]
    exact joined _ _ (K.joined_annulus_color A)
  · intro i
    exact and_congr (congrArg (· = V) (K.lower_annulus i).2.2 |> Iff.of_eq)
      (congrArg (p ∈ ·) (K.lower_annulus i).1 |> Iff.of_eq)
  · intro i
    exact and_congr (congrArg (· = V) (K.upper_annulus i).2.2 |> Iff.of_eq)
      (congrArg (p ∈ ·) (K.upper_annulus i).1 |> Iff.of_eq)

private theorem compressed_side (G : RibbonPieces) (p : Space) (a : ℝ) :
    p ∈ compressHeight a '' G.ribbonSides ↔ ∃ i, p ∈ compressHeight a '' G.ribbonSide i := by
  simp only [RibbonPieces.ribbonSides,image_iUnion,mem_iUnion]

/-- The distinguished lateral arcs join into the directed circles of any new annuli. -/
theorem ribbonSides_eq (K : StackedRepresentative G H L) :
    L.surface.ribbonSides = compressHeight 0 '' G.surface.ribbonSides ∪ compressHeight (1/2) '' H.surface.ribbonSides := by
  ext p
  rw [mem_union,compressed_side,compressed_side]
  let lo (i : RibbonIndex G.surface.toRibbonPieces) := p ∈ compressHeight 0 '' G.surface.ribbonSide i
  let up (i : RibbonIndex H.surface.toRibbonPieces) := p ∈ compressHeight (1/2) '' H.surface.ribbonSide i
  have joined (A : JoinedBand G.surface H.surface) : p ∈ joinedSide G H A ↔
      ∃ b, joinedComponent _ _ b = A ∧ Sum.elim (lo ∘ Sum.inl) (up ∘ Sum.inl) b := by
    constructor
    · intro h
      obtain ⟨⟨b,hb⟩,h⟩ := mem_iUnion.mp h
      exact ⟨b,hb,by cases b <;> exact h⟩
    · rintro ⟨b,hb,h⟩
      exact mem_iUnion.mpr ⟨⟨b,hb⟩,by cases b <;> exact h⟩
  rw [RibbonPieces.ribbonSides,mem_iUnion]
  apply exists_piece_iff K _ lo up
  · intro A
    change p ∈ (L.surface.band _).directedSide ↔ _
    rw [K.band_direction]
    exact joined _
  · intro A
    change p ∈ (L.surface.annulus _).directedBoundary ↔ _
    rw [K.joined_annulus_direction]
    exact joined _
  · intro i
    exact Iff.of_eq (congrArg (p ∈ ·) (K.lower_annulus i).2.1)
  · intro i
    exact Iff.of_eq (congrArg (p ∈ ·) (K.upper_annulus i).2.1)

end StackedRepresentative
end Turaev94.RibbonGraphs

