/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Elementary
public import Turaev94.RibbonGraphs.CategoryLaws.ShearMatching
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Tensoring with the empty ribbon graph

When one input is empty, the other input supplies all pieces and the
boundary displacement is zero. Undoing that single shear carries the entire
decorated juxtaposition back to its nonempty-side presentation. The argument
also covers the case in which both graphs are empty.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)}

/-- The left tensor unit law on arbitrary decorated representatives. -/
theorem IsJuxtaposition.empty_left {G : ColoredRibbonSurface C s t}
    {L : ColoredRibbonSurface C ([] ++ s) ([] ++ t)}
    (h : IsJuxtaposition (verticalTangle ([] : List (SignedColor C))).val G L) :
    HEq L.isotopyClass G.isotopyClass := by
  obtain ⟨J⟩ := h
  let right (α : Type) := (Equiv.emptySum (Fin 0) α).symm
  have hG : LateralInclusion G L J.placement.rightShift
      ((right _).trans J.bands) ((right _).trans J.annuli) ((right _).trans J.coupons) :=
    J.right
  have hs := J.placement.boundary_shears
  exact (hG.isotopyClass_heq (List.nil_append _).symm (List.nil_append _).symm
    J.placement.right_smooth (by simpa only [List.length_nil, Nat.cast_zero] using hs.2.2.1)
    (by simpa only [List.length_nil, Nat.cast_zero] using hs.2.2.2)).symm

/-- The right tensor unit law on arbitrary decorated representatives. -/
theorem IsJuxtaposition.empty_right {G : ColoredRibbonSurface C s t}
    {L : ColoredRibbonSurface C (s ++ []) (t ++ [])}
    (h : IsJuxtaposition G (verticalTangle ([] : List (SignedColor C))).val L) :
    HEq L.isotopyClass G.isotopyClass := by
  obtain ⟨J⟩ := h
  let left (α : Type) := (Equiv.sumEmpty α (Fin 0)).symm
  have hG : LateralInclusion G L J.placement.leftShift
      ((left _).trans J.bands) ((left _).trans J.annuli) ((left _).trans J.coupons) :=
    J.left
  have hs := J.placement.boundary_shears
  exact (hG.isotopyClass_heq (List.append_nil _).symm (List.append_nil _).symm
    J.placement.left_smooth hs.1 hs.2.1).symm

end Turaev94.RibbonGraphs

