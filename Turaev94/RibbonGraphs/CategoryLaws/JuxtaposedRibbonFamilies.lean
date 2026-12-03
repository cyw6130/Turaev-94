/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.RibbonFamilies
public import Turaev94.RibbonGraphs.CategoryProofs.ShearTransport

/-!
# Ribbon families under lateral inclusion and juxtaposition

The chart equations transport each individual oriented patch and its
selected side. Taking the disjoint union over the two piece index sets
gives the corresponding formulas for arbitrary colored ribbon families.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t u v w : List (SignedColor C)} {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C t u}
    {L : ColoredRibbonSurface C v w} {N : ColoredRibbonSurface C (r++t) (s++u)}
    {f : ℝ → ℝ} {iB iA iC} (P : LateralInclusion G L f iB iA iC)

include P in
theorem LateralInclusion.ribbon_color (i : RibbonIndex G.surface.toRibbonPieces) :
    L.ribbonColor (Sum.map iB iA i) = G.ribbonColor i := by
  cases i with | inl i => exact P.band_color i | inr i => exact P.annulus_color i

include P in
theorem LateralInclusion.ribbon_oriented (hf : ContDiff ℝ ∞ f) (i : RibbonIndex G.surface.toRibbonPieces) :
    (L.surface.ribbonPatch (Sum.map iB iA i)).orientedSupport = lateralTangent f '' (G.surface.ribbonPatch i).orientedSupport := by
  rw [← SmoothPatch.shear_orientedSupport _ hf]
  apply SmoothPatch.orientedSupport_eq_of_eqOn
  cases i with | inl i => exact fun _ ↦ P.band i _ | inr i => exact fun _ ↦ P.annulus i _

include P in
theorem LateralInclusion.ribbon_side (i : RibbonIndex G.surface.toRibbonPieces) :
    L.surface.ribbonSide (Sum.map iB iA i) = lateralShift f '' G.surface.ribbonSide i := by
  cases i with
  | inl i =>
    change (L.surface.band _).directedSide = lateralShift f '' (G.surface.band _).directedSide
    unfold Band.directedSide
    rw [P.start,image_image]
    exact image_congr fun x hx ↦ P.band i _ ⟨by split_ifs <;> norm_num,hx⟩
  | inr i =>
    change (L.surface.annulus _).directedBoundary = lateralShift f '' (G.surface.annulus _).directedBoundary
    unfold Annulus.directedBoundary SmoothPatch.base
    rw [P.direction,image_image]
    exact image_congr fun x hx ↦ P.annulus i _ ⟨hx,by split_ifs <;> norm_num [Base.coordinate]⟩

private theorem exists_side_iff (J : Juxtaposition G H N) (out : RibbonIndex N.surface.toRibbonPieces → Prop) :
    (∃ i, out i) ↔ (∃ i : RibbonIndex G.surface.toRibbonPieces, out (Sum.map (J.bands ∘ Sum.inl) (J.annuli ∘ Sum.inl) i)) ∨
      ∃ i : RibbonIndex H.surface.toRibbonPieces, out (Sum.map (J.bands ∘ Sum.inr) (J.annuli ∘ Sum.inr) i) := by
  constructor
  · rintro ⟨i|i,h⟩
    · obtain ⟨i|i,rfl⟩ := J.bands.surjective i
      · exact Or.inl ⟨.inl i,h⟩
      · exact Or.inr ⟨.inl i,h⟩
    · obtain ⟨i|i,rfl⟩ := J.annuli.surjective i
      · exact Or.inl ⟨.inr i,h⟩
      · exact Or.inr ⟨.inr i,h⟩
  · rintro (⟨i,h⟩|⟨i,h⟩) <;> exact ⟨_,h⟩

include P in
private theorem side_oriented_iff (hf : ContDiff ℝ ∞ f) (V : C) (p : Space × Space) :
    (∃ i : RibbonIndex G.surface.toRibbonPieces, L.ribbonColor (Sum.map iB iA i) = V ∧
      p ∈ (L.surface.ribbonPatch (Sum.map iB iA i)).orientedSupport) ↔ p ∈ lateralTangent f '' G.orientedRibbons V := by
  simp only [P.ribbon_color,P.ribbon_oriented hf]
  constructor
  · rintro ⟨i,hi,x,hx,rfl⟩
    exact ⟨x,⟨i,hi,hx⟩,rfl⟩
  · rintro ⟨x,⟨i,hi,hx⟩,rfl⟩
    exact ⟨i,hi,mem_image_of_mem _ hx⟩

theorem Juxtaposition.orientedRibbons_eq (J : Juxtaposition G H N) (V : C) :
    N.orientedRibbons V = lateralTangent J.placement.leftShift '' G.orientedRibbons V ∪
      lateralTangent J.placement.rightShift '' H.orientedRibbons V := by
  ext x
  exact (exists_side_iff J _).trans ((side_oriented_iff J.left J.placement.left_smooth V x).or
    (side_oriented_iff J.right J.placement.right_smooth V x))

theorem Juxtaposition.ribbonSides_eq (J : Juxtaposition G H N) :
    N.surface.ribbonSides = lateralShift J.placement.leftShift '' G.surface.ribbonSides ∪
      lateralShift J.placement.rightShift '' H.surface.ribbonSides := by
  ext x
  simp only [RibbonPieces.ribbonSides,image_iUnion,mem_iUnion,mem_union]
  exact (exists_side_iff J _).trans (or_congr (exists_congr fun i ↦ Iff.of_eq
    (congrArg (x ∈ ·) (J.left.ribbon_side i))) (exists_congr fun i ↦ Iff.of_eq
    (congrArg (x ∈ ·) (J.right.ribbon_side i))))

end Turaev94.RibbonGraphs

