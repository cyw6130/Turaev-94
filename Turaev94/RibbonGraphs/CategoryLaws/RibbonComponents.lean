/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
import Mathlib.Topology.Connected.Clopen

/-!
# Connected components of the union of bands and annuli

Band and annulus patches are disjoint compact connected sets. An equality
of their unions under a homeomorphism therefore identifies the individual
patches without choosing an order in which to follow the seam joins.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

private theorem contained_component {X i : Type*} [TopologicalSpace X] [Finite i]
    (B : i → Set X) (hc : ∀ j, IsClosed (B j)) (hd : Pairwise fun j k ↦ Disjoint (B j) (B k))
    {S : Set X} (hs : IsConnected S) (h : S ⊆ ⋃ j, B j) : ∃ j, S ⊆ B j := by
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨j,hj⟩ := mem_iUnion.mp (h hx)
  let K := ⋃ k : {k : i // k ≠ j}, B k.val
  have hK : IsClosed K := isClosed_iUnion_of_finite fun k ↦ hc k.val
  have sep : Disjoint (B j) K := disjoint_iUnion_right.mpr fun k ↦ hd k.property.symm
  have cover : S ⊆ B j ∪ K := by
    intro y hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp (h hy)
    by_cases eq : k = j
    · exact Or.inl (eq ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,eq⟩,hk⟩)
  refine ⟨j,?_⟩
  obtain yes|no := isPreconnected_iff_subset_of_disjoint_closed.mp hs.isPreconnected
    (B j) K (hc j) hK cover (by rw [sep.inter_eq,inter_empty])
  · exact yes
  · exact (disjoint_left.mp sep hj (no hx)).elim

/-- A finite disjoint union of closed connected nonempty patches determines their indexing
up to the unique bijection induced by equal patch supports. -/
theorem exists_equiv_of_connected_patch_union {X ι κ : Type*} [TopologicalSpace X] [Finite ι] [Finite κ]
    (A : ι → Set X) (B : κ → Set X) (ac : ∀ i, IsClosed (A i)) (bc : ∀ j, IsClosed (B j))
    (an : ∀ i, IsConnected (A i)) (bn : ∀ j, IsConnected (B j))
    (ad : Pairwise fun i j ↦ Disjoint (A i) (A j)) (bd : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (union_eq : (⋃ i, A i) = ⋃ j, B j) : ∃ e : ι ≃ κ, ∀ i, A i = B (e i) := by
  choose f hf using fun i ↦ contained_component B bc bd (an i) ((subset_iUnion A i).trans union_eq.le)
  choose g hg using fun j ↦ contained_component A ac ad (bn j) ((subset_iUnion B j).trans union_eq.ge)
  have left (i) : g (f i) = i := by
    by_contra ne
    obtain ⟨x,hx⟩ := (an i).nonempty
    exact disjoint_left.mp (ad ne) (hg _ (hf _ hx)) hx
  have right (j) : f (g j) = j := by
    by_contra ne
    obtain ⟨x,hx⟩ := (bn j).nonempty
    exact disjoint_left.mp (bd ne) (hf _ (hg _ hx)) hx
  exact ⟨⟨f,g,left,right⟩,fun i ↦ (hf i).antisymm (by simpa only [left i] using hg (f i))⟩

/-- An index for a band or an annulus, including an annulus created by stacking. -/
abbrev RibbonIndex (P : RibbonPieces) := Fin P.bands ⊕ Fin P.annuli

/-- The smooth chart of an indexed ribbon piece. -/
def RibbonPieces.ribbonPatch (P : RibbonPieces) : RibbonIndex P → SmoothPatch
  | .inl b => (P.band b).toSmoothPatch
  | .inr a => (P.annulus a).toSmoothPatch

/-- The chosen boundary arc or circle recording the core direction. -/
def RibbonPieces.ribbonSide (P : RibbonPieces) : RibbonIndex P → Set Space
  | .inl b => (P.band b).directedSide
  | .inr a => (P.annulus a).directedBoundary

/-- The object coloring a band or annulus. -/
def ColoredRibbonSurface.ribbonColor {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s : List (SignedColor C)} (G : ColoredRibbonSurface C r s) : RibbonIndex G.surface.toRibbonPieces → C :=
  Sum.elim G.bandColor G.annulusColor

theorem SmoothPatch.isConnected_support (P : SmoothPatch) : _root_.IsConnected P.support :=
  (isConnected_Icc (show (0:ℝ) ≤ 1 by norm_num)).prod (isConnected_Icc zero_le_one) |>.image _ P.smooth.continuous.continuousOn

theorem RibbonSurface.disjoint_ribbonPatches (G : RibbonSurface k l) :
    Pairwise fun i j ↦ Disjoint (G.ribbonPatch i).support (G.ribbonPatch j).support := by
  rintro (b|a) (c|d) ne
  · exact G.disjoint_bands (fun he ↦ ne (congrArg Sum.inl he))
  · exact G.band_annulus b d
  · exact (G.band_annulus c a).symm
  · exact G.disjoint_annuli (fun he ↦ ne (congrArg Sum.inr he))

end Turaev94.RibbonGraphs

