/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlSlicing
public import Turaev94.RibbonGraphs.Composition
import Turaev94.RibbonGraphs.CategoryLaws.VerticalDescent
import Turaev94.RibbonGraphs.RealizationProofs.InverseStacks
import Turaev94.RibbonGraphs.RealizationProofs.SlicedCompRealization

/-!
# The two stacked blackboard curls of Turaev I.4.7

Stack the geometric slices of a positive and a negative curl. Replacing each
by its helicoid identifies the resulting surface with a straight ribbon.
The slices of that same stack read the identity in the tangle presentation.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl.Drawing

open CategoryTheory SignedColor StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- For either order of opposite curls and either choice of drawing radii,
the geometric stack has a complete slicing equivalent to the vertical word. -/
theorem exists_sliced_opposite_curls {σ : CrossingSign}
    (A : Drawing σ) (B : Drawing σ.reverse) (V : C) :
    ∃ (K : ColoredRibbonSurface C [down V] [down V]) (D : StandardProjection K) (d : D.SlicedProjection),
      Nonempty (StackedRepresentative (A.tangle V).val (B.tangle V).val K) ∧
      d.realization = (verticalTangle [down V]).val.isotopyClass ∧
      WordEquiv false d.readWord (.id [down V]) := by
  obtain ⟨a,ha⟩ := A.exists_slicing V
  obtain ⟨b,hb⟩ := B.exists_slicing V
  obtain ⟨K,D,d,⟨S⟩,read⟩ := a.exists_sliced_stack b
  have lower := ambientIsotopic_coloredTangle (turns σ) A.radius (down V) A.blackboard
  have upper := ambientIsotopic_coloredTangle (turns σ.reverse) B.radius (down V) B.blackboard
  have sign : turns σ.reverse = -turns σ := by cases σ <;> rfl
  change AmbientIsotopic (Twist.coloredTangle (turns σ.reverse) (down V)).val (B.tangle V).val at upper
  rw [sign] at upper
  have iso := (Twist.inverseStack_stacked (turns σ) (down V)).ambientIsotopic_of_ambientIsotopic S lower upper
  refine ⟨K,D,d,⟨S⟩,iso.isotopyClass_eq.symm.trans (Twist.inverseStack_isotopyClass ..),?_⟩
  apply (read.trans (ha.comp hb)).trans
  cases σ with
  | pos => exact .tangle (.twistPosNeg V)
  | neg => exact .tangle (.twistNegPos V)

end Turaev94.RibbonGraphs.Curl.Drawing
