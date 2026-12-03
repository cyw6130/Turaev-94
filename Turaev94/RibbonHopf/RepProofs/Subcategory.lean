/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Quasimodular
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Ribbon structure on a dual-closed full monoidal subcategory
-/

@[expose] public section

namespace Turaev94.RibbonSubcategory

open CategoryTheory MonoidalCategory ExactPairing TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [BalancedCategory C] [RibbonCategory C]
  (P : ObjectProperty C) [P.IsMonoidal] (hd : ∀ X, P X → P Xᘁ)

/-- Restrict the ambient right cup and cap to the full subcategory. -/
@[instance_reducible] def rightDual (X : P.FullSubcategory) : HasRightDual X where
  rightDual := ⟨X.objᘁ, hd X.obj X.property⟩
  exact := {
    coevaluation' := ObjectProperty.homMk (η_ X.obj X.objᘁ)
    evaluation' := ObjectProperty.homMk (ε_ X.obj X.objᘁ)
    coevaluation_evaluation' := ObjectProperty.hom_ext _ (ExactPairing.coevaluation_evaluation _ _)
    evaluation_coevaluation' := ObjectProperty.hom_ext _ (ExactPairing.evaluation_coevaluation _ _) }

/-- The restricted right duals give rigidity by the subcategory's braiding. -/
@[instance_reducible] noncomputable def rigidCategory : RigidCategory P.FullSubcategory := by
  letI (X : P.FullSubcategory) : HasRightDual X := rightDual P hd X
  exact { rightDual := fun _ => inferInstance,
          leftDual := fun _ => BraidedCategory.hasLeftDualOfHasRightDual }

/-- The twist on a full monoidal subcategory is the ambient twist on each object. -/
@[instance_reducible] noncomputable def balancedCategory : BalancedCategory P.FullSubcategory where
  twist := NatIso.ofComponents (fun X => P.isoMk (BalancedCategory.twist.app X.obj)) fun f =>
    ObjectProperty.hom_ext _ (BalancedCategory.twist.hom.naturality f.hom)
  twist_tensor X Y := ObjectProperty.hom_ext _ (BalancedCategory.twist_tensor X.obj Y.obj)

theorem ribbonCategory :
    letI := rigidCategory P hd
    letI := balancedCategory P
    RibbonCategory P.FullSubcategory := by
  let _ := rigidCategory P hd
  let _ := balancedCategory P
  exact ⟨fun X => ObjectProperty.hom_ext _ (RibbonCategory.twist_rightDual X.obj)⟩

theorem ribbonTrace_hom {X : P.FullSubcategory} (f : X ⟶ X) :
    letI := rigidCategory P hd
    letI := balancedCategory P
    letI := ribbonCategory P hd
    (ribbonTrace f).hom = ribbonTrace f.hom := by
  let _ := rigidCategory P hd
  let _ := balancedCategory P
  let _ := ribbonCategory P hd
  rw [ribbonTrace_eq, ribbonTrace_eq]
  rfl

variable [Preadditive C]

theorem quasidominatedBy_fullSubcategory {I : Type*} {V : I → P.FullSubcategory}
    (X : P.FullSubcategory) (h : QuasidominatedBy (fun i => (V i).obj) X.obj) :
    letI := rigidCategory P hd
    letI := balancedCategory P
    letI := ribbonCategory P hd
    QuasidominatedBy V X := by
  let _ := rigidCategory P hd
  let _ := balancedCategory P
  let _ := ribbonCategory P hd
  obtain ⟨n, s, g, f, h⟩ := h
  refine ⟨n, s, fun i => ObjectProperty.homMk (g i), fun i => ObjectProperty.homMk (f i), ?_⟩
  intro a
  apply ObjectProperty.hom_ext
  change (ribbonTrace (_ ≫ a)).hom = 0
  rw [ribbonTrace_hom]
  let v (i : Fin n) : X ⟶ X := ObjectProperty.homMk (Y := V (s i)) (g i) ≫
    ObjectProperty.homMk (f i)
  have he : (∑ i, v i).hom = ∑ i, g i ≫ f i := P.ι.map_sum v Finset.univ
  change ribbonTrace ((𝟙 X.obj - (∑ i, v i).hom) ≫ a.hom) = 0
  rw [he]
  exact h a.hom

end Turaev94.RibbonSubcategory
