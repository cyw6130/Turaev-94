/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations

/-!
# Closing a cut surgery component

Closing a word with one downward end on either side takes the ribbon trace
of its endomorphism. Reversing a cut component takes the right adjoint mate,
with the chosen dual-color isomorphism identifying the two labels.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory MonoidalCategory TauCeti SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {X : C}

/-- Join the two ends of a one-strand endomorphism with a cup and an opposite cap. -/
def traceClosure (w : RibbonWord [down X] [down X]) : RibbonWord ([] : List (SignedColor C)) [] :=
  (cup X).comp ((w.tensor (.id [up X])).comp (capNeg X))

variable [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]

/-- Reading the closure of a cut word computes the ribbon trace on its strand color. -/
theorem evalWord_traceClosure (w : RibbonWord [down X] [down X]) {f : X ⟶ X}
    (hw : evalWord w = (ρ_ X).hom ≫ f ≫ (ρ_ X).inv) :
    evalWord w.traceClosure = ribbonTrace f := by
  rw [ribbonTrace_eq]
  dsimp only [traceClosure, cup, capNeg, evalWord, evalGenerator, boundaryPairIso,
    boundaryAppendIso, boundaryObject, SignedColor.object, List.cons_append, List.nil_append,
    whiskerLeftIso, Iso.trans, Iso.symm]
  rw [hw]
  monoidal

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- The closure of the dual mate has the same evaluation, including the relabeling
by the chosen isomorphism from the new color to the right dual. -/
theorem evalWord_traceClosure_dual {Y : C} (e : Y ≅ Xᘁ) (f : X ⟶ X)
    {w : RibbonWord [down X] [down X]} {v : RibbonWord [down Y] [down Y]}
    (hw : evalWord w = (ρ_ X).hom ≫ f ≫ (ρ_ X).inv)
    (hv : evalWord v = (ρ_ Y).hom ≫ (e.hom ≫ fᘁ ≫ e.inv) ≫ (ρ_ Y).inv) :
    evalWord v.traceClosure = evalWord w.traceClosure := by
  rw [evalWord_traceClosure v hv, evalWord_traceClosure w hw]
  exact (TauCeti.trace_conj e.symm (fᘁ)).trans (TauCeti.trace_rightAdjointMate f)

end Turaev94.RibbonWord
