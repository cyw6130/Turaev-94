/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.ModularCategories.Basic
public import TauCeti.CategoryTheory.Semisimple.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim

/-!
# Scalar colors of a ribbon fusion category
-/

@[expose] public section

namespace Turaev94

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti
universe w u v

noncomputable section

/-- Use the simple representatives and transport the biproduct resolutions to those colours. -/
def ofFiniteSemisimple (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] : SemisimpleCategory k C (SimpleClasses C) := by
  classical
  let u := SimpleClasses.classOf (𝟙_ C)
  let color (i : SimpleClasses C) := if i = u then 𝟙_ C else i.repr
  let e (i : SimpleClasses C) : color i ≅ i.repr := by
    by_cases h : i = u
    · subst i
      simpa only [color, ite_eq_left rfl] using (SimpleClasses.classOfReprIso (𝟙_ C)).symm
    · exact eqToIso (ite_eq_right h)
  letI (i : SimpleClasses C) : Simple (color i) := by
    by_cases h : i = u
    · simpa only [color, ite_eq_left h] using (inferInstance : Simple (𝟙_ C))
    · simpa only [color, ite_eq_right h] using (inferInstance : Simple i.repr)
  refine {
    obj := color
    unitColor := u
    unit_eq := ite_eq_left rfl
    dual := SimpleClasses.dual
    dualIso := fun i ↦ e i.dual ≪≫ SimpleClasses.dualReprIso i ≪≫ (e i).rightAdjointMate
    schur := fun i ↦ bijective_algebraMap_end_of_simple k (color i)
    hom_eq_zero := ?_
    dominates := ?_ }
  · intro X
    obtain ⟨ι, _, V, _, _, ⟨b⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let t := (Fintype.equivFin ι).symm
    let a (i : ι) := e (SimpleClasses.classOf (V i)) ≪≫ SimpleClasses.classOfReprIso (V i)
    refine ⟨Fintype.card ι, fun r ↦ SimpleClasses.classOf (V (t r)),
      fun r ↦ b.hom ≫ biproduct.π V (t r) ≫ (a (t r)).inv,
      fun r ↦ (a (t r)).hom ≫ biproduct.ι V (t r) ≫ b.inv, ?_⟩
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) b.inv]
    rw [← Preadditive.sum_comp, t.sum_comp (fun i ↦ biproduct.π V i ≫ biproduct.ι V i),
      biproduct.total, Category.id_comp, b.hom_inv_id]
  · intro i j h f
    have hz : (e i).inv ≫ f ≫ (e j).hom = 0 :=
      (SimpleClasses.homOrthogonal_repr h).elim _ _
    simpa only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      comp_zero, zero_comp] using congrArg (fun g ↦ (e i).hom ≫ g ≫ (e j).inv) hz

end

end Turaev94
