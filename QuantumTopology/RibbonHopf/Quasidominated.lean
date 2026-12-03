/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import QuantumTopology.RibbonHopf.Purification

/-!
# The category of quasidominated representations
Morphisms are all intertwiners between the specified modules. The two forgetful
functors retain their original actions and underlying ground modules.
-/

@[expose] public section

namespace QuantumTopology.ModularHopfDatum

open CategoryTheory
open scoped TensorProduct

variable {K A I : Type*} [CommRing K] [Ring A] [HopfAlgebra K A] [Fintype I] [DecidableEq I]
  {H : RibbonHopfAlgebra K A} (D : ModularHopfDatum H I)

/-- The actual A-module represented by a quasidominated object. -/
abbrev underlyingModule (X : {X : FiniteProjectiveRep K A // D.Quasidominates X}) :
    ModuleCat A := ModuleCat.of A X.val.carrier

/-- The full category of finite projective representations quasidominated by the colors. -/
abbrev QuasidominatedRep := InducedCategory (ModuleCat A) D.underlyingModule

/-- Inclusion of the quasidominated representations into the native module category. -/
abbrev inclusion : D.QuasidominatedRep ⥤ ModuleCat A := inducedFunctor D.underlyingModule

/-- Forget the action, keeping the specified scalar module on each representation. -/
def forgetToBase : D.QuasidominatedRep ⥤ ModuleCat K where
  obj X := ModuleCat.of K X.val.carrier
  map f := ModuleCat.ofHom (f.hom.hom.restrictScalars K)

/-- Each color resolves its own identity in one summand. -/
def color (i : I) : D.QuasidominatedRep := by
  refine ⟨D.obj i, 1, fun _ ↦ i, fun _ ↦ LinearMap.id, fun _ ↦ LinearMap.id, ?_⟩
  intro f
  simp only [LinearMap.comp_id, Fin.sum_univ_one, sub_self, LinearMap.comp_zero,
    LinearMap.restrictScalars_zero, RibbonHopfAlgebra.quantumTrace, map_zero]

end QuantumTopology.ModularHopfDatum
