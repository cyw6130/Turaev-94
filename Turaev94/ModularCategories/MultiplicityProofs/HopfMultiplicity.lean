/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.MultiplicityProofs.DimensionVector
public import Turaev94.ModularCategories.MultiplicityProofs.HopfOperator

/-!
# Decomposing the color of a closed Hopf link
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

universe w v u t

variable {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {I : Type t}

namespace SemisimpleCategory

variable (F : SemisimpleCategory K C I)

/-- Inserting a resolution on a component of the Hopf link gives its multiplicity expansion. -/
theorem sum_dimensionVector_hopfLinkMatrix (X : C) (r : I) :
    (F.dimensionVector X).sum (fun k a ↦ a * F.hopfLinkMatrix k r) =
      F.scalarTrace (monodromy X (F.obj r)) := by
  obtain ⟨n, s, g, f, h⟩ := F.dominates X
  let R := F.obj r
  have summand (q : Fin n) :
      F.scalarTrace ((g q ≫ f q) ▷ R ≫ monodromy X R) =
        F.schurScalar (s q) (f q ≫ g q) * F.hopfLinkMatrix (s q) r := by
    rw [comp_whiskerRight, Category.assoc, monodromy_naturality, F.scalarTrace_comp_comm,
      Category.assoc, ← comp_whiskerRight]
    obtain ⟨z, hz⟩ := (F.schurScalar (s q)).symm.surjective (f q ≫ g q)
    rw [F.schurScalar_symm_apply] at hz
    rw [← hz, F.schurScalar_smul_id, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.comp_smul, Category.comp_id, F.scalarTrace_smul]
    rfl
  change Finsupp.linearCombination K (fun k ↦ F.hopfLinkMatrix k r) (F.dimensionVector X) = _
  rw [F.dimensionVector_eq_sum_single s g f h, map_sum]
  simp only [Finsupp.linearCombination_single, smul_eq_mul, ← summand, ← F.scalarTrace_sum,
    ← Preadditive.sum_comp, ← sum_whiskerRight, h, id_whiskerRight, Category.id_comp, R]

end SemisimpleCategory

end Turaev94
