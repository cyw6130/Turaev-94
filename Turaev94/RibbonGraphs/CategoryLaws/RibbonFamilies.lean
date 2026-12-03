/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.RibbonComponents
import Turaev94.RibbonGraphs.CategoryLaws.MatchingSupport
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# The union of oriented ribbons of a given color

Forgetting a positive transverse vector projects the oriented family to
the whole band and annulus support. The disjointness of these patches
also singles out the side and the orientation at each ribbon point.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

/-- Band and annulus supports, including their boundary. -/
def RibbonPieces.ribbonUnion (P : RibbonPieces) : Set Space := ⋃ i, (P.ribbonPatch i).support

/-- The selected sides of bands together with the selected boundary circles of annuli. -/
def RibbonPieces.ribbonSides (P : RibbonPieces) : Set Space := ⋃ i, P.ribbonSide i

theorem RibbonSurface.ribbonPatch_subset (G : RibbonSurface k l) (i : RibbonIndex G.toRibbonPieces) :
    (G.ribbonPatch i).support ⊆ G.support := by cases i <;> first | apply G.band_subset | apply G.annulus_subset

theorem RibbonPieces.ribbonSide_subset (P : RibbonPieces) (i : RibbonIndex P) : P.ribbonSide i ⊆ (P.ribbonPatch i).support := by
  cases i with
  | inl b =>
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,⟨by split_ifs <;> norm_num,ht⟩,rfl⟩
  | inr a => exact (P.annulus a).base_subset_support _

theorem RibbonSurface.ribbonIndex_eq_of_mem (G : RibbonSurface k l) {i j : RibbonIndex G.toRibbonPieces} {x : Space}
    (h : x ∈ (G.ribbonPatch i).support) (h' : x ∈ (G.ribbonPatch j).support) : i = j := by
  by_contra ne
  exact disjoint_left.mp (G.disjoint_ribbonPatches ne) h h'

theorem SmoothPatch.fst_mem_of_mem_orientedSupport (P : SmoothPatch) {p : Space × Space} (hp : p ∈ P.orientedSupport) :
    p.1 ∈ P.support := by obtain ⟨q,hq,he,_⟩ := hp; exact ⟨q,hq,he⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s : List (SignedColor C)}

/-- The positive transverse vectors on all bands and annuli colored by a specified object. -/
def ColoredRibbonSurface.orientedRibbons (G : ColoredRibbonSurface C r s) (V : C) : Set (Space × Space) :=
  {p | ∃ i : RibbonIndex G.surface.toRibbonPieces, G.ribbonColor i = V ∧ p ∈ (G.surface.ribbonPatch i).orientedSupport}

theorem ColoredRibbonSurface.ribbonUnion_eq (G : ColoredRibbonSurface C r s) :
    G.surface.ribbonUnion = ⋃ V, Prod.fst '' G.orientedRibbons V := by
  ext p
  obtain ⟨v,_,hb,ha,_⟩ := G.surface.orientation
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have orient : (G.surface.ribbonPatch i).positivelyOriented v := by cases i <;> first | apply hb | apply ha
    rw [← SmoothPatch.image_fst_orientedSupport _ orient] at hi
    obtain ⟨y,hy,rfl⟩ := hi
    exact mem_iUnion.mpr ⟨_,y,⟨i,rfl,hy⟩,rfl⟩
  · rintro h
    obtain ⟨_,y,⟨i,_,hi⟩,rfl⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,(G.surface.ribbonPatch i).fst_mem_of_mem_orientedSupport hi⟩

theorem AmbientIsotopy.image_ribbonUnion {F : AmbientIsotopy} {G H : ColoredRibbonSurface C r s}
    (h : ∀ V, F.tangentEndpoint '' G.orientedRibbons V = H.orientedRibbons V) :
    F.endpoint '' G.surface.ribbonUnion = H.surface.ribbonUnion := by
  rw [G.ribbonUnion_eq,H.ribbonUnion_eq,image_iUnion]
  apply iUnion_congr
  intro V
  rw [← h V,image_image,image_image]
  rfl

theorem AmbientIsotopy.exists_ribbonIndex_equiv {F : AmbientIsotopy} {G H : ColoredRibbonSurface C r s}
    (h : F.endpoint '' G.surface.ribbonUnion = H.surface.ribbonUnion) :
    ∃ e : RibbonIndex G.surface.toRibbonPieces ≃ RibbonIndex H.surface.toRibbonPieces,
      ∀ i, F.endpoint '' (G.surface.ribbonPatch i).support = (H.surface.ribbonPatch (e i)).support := by
  have f := F.differentiable_endpoint.continuous
  apply exists_equiv_of_connected_patch_union
    (fun i ↦ F.endpoint '' (G.surface.ribbonPatch i).support) (fun j ↦ (H.surface.ribbonPatch j).support)
    (fun i ↦ ((G.surface.ribbonPatch i).isCompact_support.image f).isClosed)
    (fun j ↦ (H.surface.ribbonPatch j).isCompact_support.isClosed)
    (fun i ↦ (G.surface.ribbonPatch i).isConnected_support.image _ f.continuousOn)
    (fun i ↦ (H.surface.ribbonPatch i).isConnected_support) _ H.surface.disjoint_ribbonPatches
    (by rw [← image_iUnion]; exact h)
  rintro i j ne
  apply disjoint_image_image
  intro x hx y hy he
  have eq := F.leftInvOn_endpoint.injOn (G.surface.in_slab _ (G.surface.ribbonPatch_subset _ hx))
    (G.surface.in_slab _ (G.surface.ribbonPatch_subset _ hy)) he
  exact disjoint_left.mp (G.surface.disjoint_ribbonPatches ne) hx (eq.symm ▸ hy)

end Turaev94.RibbonGraphs

