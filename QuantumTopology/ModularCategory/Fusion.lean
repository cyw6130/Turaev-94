/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.ModularCategory.Basic
public import TauCeti.CategoryTheory.Semisimple.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim

/-!
# Scalar colors of a ribbon fusion category
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
universe w u v

noncomputable section

/-- Use the simple representatives and transport the biproduct resolutions to those colours. -/
def ofFiniteSemisimple (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [Fintype (SimpleClasses C)] : TuraevFamily k C (SimpleClasses C) where
  obj := SimpleClasses.repr
  unitColor := SimpleClasses.classOf (𝟙_ C)
  unitIso := SimpleClasses.classOfReprIso (𝟙_ C)
  dual := SimpleClasses.dual
  dualIso := SimpleClasses.dualReprIso
  dual_involutive := SimpleClasses.dual_dual
  distinct := fun i j ↦ (SimpleClasses.eq_iff_nonempty_iso i j).2
  schur := fun i ↦ bijective_algebraMap_end_of_simple k i.repr
  unitSchur := bijective_algebraMap_end_of_simple k (𝟙_ C)
  dominates := by
    classical
    intro X
    obtain ⟨ι, _, V, _, _, ⟨e⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let t := (Fintype.equivFin ι).symm
    let a (i : ι) := SimpleClasses.classOfReprIso (V i)
    refine ⟨Fintype.card ι, fun r ↦ SimpleClasses.classOf (V (t r)),
      fun r ↦ e.hom ≫ biproduct.π V (t r) ≫ (a (t r)).inv,
      fun r ↦ (a (t r)).hom ≫ biproduct.ι V (t r) ≫ e.inv, ?_⟩
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
    rw [← Preadditive.sum_comp, t.sum_comp (fun i ↦ biproduct.π V i ≫ biproduct.ι V i),
      biproduct.total, Category.id_comp, e.hom_inv_id]

end

end QuantumTopology
