/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.StackMatching
public import Turaev94.RibbonGraphs.RealizationProofs.BandBases
public import Turaev94.RibbonGraphs.Composition

/-!
# Uniqueness of a decorated vertical stack

Two representatives of the same stack give identical oriented patches after the component
numbers are identified. A color on a joined component is fixed by any one of its original
bands. On the open components the free boundary data and the compressed coupon slots identify
both band bases, including the starting end. The stationary isotopy gives the colored matching.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
  {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
  {J K : ColoredRibbonSurface C r t}

/-- Colors carried by one joined component are uniquely determined. -/
theorem carriesColor_unique {A : JoinedBand G.surface H.surface} {V W : C}
    (h : carriesColor G H A V) (h' : carriesColor G H A W) : V = W := by
  obtain ⟨b,rfl⟩ := Quotient.exists_rep A
  exact (h b rfl).symm.trans (h' b rfl)

/-- Given one stack, the geometric existential in the graph composition clause is
exactly equality with the class of that stack. -/
theorem StackedRepresentative.exists_iff (X : StackedRepresentative G H J) (g : RibbonGraphHom C r t) :
    (∃ K, Nonempty (StackedRepresentative G H K) ∧ K.isotopyClass = g) ↔ J.isotopyClass = g :=
  ⟨fun ⟨_,⟨Y⟩,hk⟩ ↦ (X.isotopyClass_eq Y).trans hk,fun hj ↦ ⟨_,⟨X⟩,hj⟩⟩

end Turaev94.RibbonGraphs
