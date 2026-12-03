/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.IdentityComponents
public import Turaev94.RibbonGraphs.CategoryLaws.PieceCollars
public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Elementary
import Turaev94.RibbonGraphs.Stacking

/-!
# Oriented pieces in a stack with an identity

The component of a surviving band consists of its affine image and one
compressed vertical rectangle for every incident slot on the insertion plane.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

/-- The oriented product rectangles extending one band's free slots through the slab. -/
def RibbonSurface.verticalExtension (G : RibbonSurface k l) (e : Base) (b : Fin G.bands) :
    Set (Space × Space) := {x | x.1 ∈ slab ∧ G.bandSlot e b x.1.1 x.1.2.1 x.2.2.1}

private theorem mem_compressed_extension (G : RibbonSurface k l) (e : Base) (b : Fin G.bands)
    (dir : Fin (e.slots k l) → Base) (a : ℝ) (x : Space × Space) :
    x ∈ compressTangent a '' G.verticalExtension e b ↔ ∃ i, (G.freeEnd e i).1 = b ∧
      x ∈ compressTangent a '' (verticalBand i (dir i)).orientedSupport := by
  constructor
  · rintro ⟨⟨p,w⟩,⟨hs,⟨i,hi,hp⟩,hw⟩,rfl⟩
    refine ⟨i,hi,⟨(p,w), (mem_verticalBand_orientedSupport ..).mpr ⟨hs,?_,hw⟩,rfl⟩⟩
    exact (mem_standardInterval_change_height i p.1 p.2.1 0 p.2.2).mp hp
  · rintro ⟨i,hi,⟨⟨p,w⟩,hm,rfl⟩⟩
    obtain ⟨hs,hp,hw⟩ := (mem_verticalBand_orientedSupport ..).mp hm
    exact ⟨(p,w),⟨hs,⟨i,hi,(mem_standardInterval_change_height i p.1 p.2.1 p.2.2 0).mp hp⟩,hw⟩,rfl⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s : List (SignedColor C)} (G : ColoredRibbonSurface C r s) (b : Fin G.surface.bands)

theorem joinedOrientation_lower_identity :
    joinedOrientation (verticalTangle r).val G (joinedComponent _ _ (.inr b)) =
      compressTangent (1/2) '' (G.surface.band b).orientedSupport ∪
        compressTangent 0 '' G.surface.verticalExtension .bottom b := by
  let dir (i : Fin r.length) := strandStart r[i]
  ext x
  rw [mem_union, mem_compressed_extension G.surface .bottom b dir]
  exact G.surface.mem_iUnion_lower_identity dir (fun i ↦
    let data := stackBandData (verticalTangle r).val G i
    compressTangent data.1 '' data.2.1.orientedSupport) b x

theorem joinedOrientation_upper_identity :
    joinedOrientation G (verticalTangle s).val (joinedComponent _ _ (.inl b)) =
      compressTangent 0 '' (G.surface.band b).orientedSupport ∪
        compressTangent (1/2) '' G.surface.verticalExtension .top b := by
  let dir (i : Fin s.length) := strandStart s[i]
  ext x
  rw [mem_union, mem_compressed_extension G.surface .top b dir]
  exact G.surface.mem_iUnion_upper_identity dir (fun i ↦
    let data := stackBandData G (verticalTangle s).val i
    compressTangent data.1 '' data.2.1.orientedSupport) b x

end Turaev94.RibbonGraphs

