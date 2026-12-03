/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.ModularCategory.Basic

/-!
# Cutting and cabling a Kirby-colored ribbon
The cut component is the variable of a natural transformation. Its parallel copy
carries the open strand X. Both partial closures have boundary B ⊗ X → B' ⊗ X.
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory MonoidalCategory ExactPairing TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [BalancedCategory C] [RibbonCategory C]

attribute [local instance] pivotalOfBalanced

/-- Close the rightmost ribbon, keeping the incoming and outgoing boundary objects. -/
noncomputable def ribbonPartialTrace {B B' : C} (V : C) (f : B ⊗ V ⟶ B' ⊗ V) : B ⟶ B' :=
  (ρ_ B).inv ≫ B ◁ η_ V Vᘁ ≫ (α_ B V Vᘁ).inv ≫ f ▷ Vᘁ ≫
    (α_ B' V Vᘁ).hom ≫ B' ◁ @evaluation C _ _ Vᘁ V (pivotalExactPairing V) ≫ (ρ_ B').hom

namespace TuraevFamily

variable {K I : Type*} [CommRing K] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] (F : TuraevFamily K C I)
  {B B' : C}

/-- Weight and close the distinguished component of a cut ribbon evaluation. -/
noncomputable def kirbyClosure (t : tensorLeft B ⟶ tensorLeft B') : B ⟶ B' :=
  ∑ i, F.colorDim i • ribbonPartialTrace (F.obj i) (t.app (F.obj i))

/-- Carry X around the distinguished component as a ribbon parallel, then
close only the original component. -/
noncomputable def cabledKirbyClosure (t : tensorLeft B ⟶ tensorLeft B') (X : C) :
    B ⊗ X ⟶ B' ⊗ X :=
  ∑ i, F.colorDim i • ribbonPartialTrace (F.obj i)
    ((α_ B X (F.obj i)).hom ≫ t.app (X ⊗ F.obj i) ≫ (α_ B' X (F.obj i)).inv)

end TuraevFamily

end QuantumTopology
