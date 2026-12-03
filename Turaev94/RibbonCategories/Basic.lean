/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon

/-!
# Ribbon traces and mirror ribbon categories

The trace and dimension take values in the endomorphisms of the tensor unit
(Turaev 1994, I.1.5). In a ribbon Ab-category, the hom groups are preadditive
and tensor product is bilinear (II.1.1). The mirror keeps the chosen duals
and reverses the braiding and twist (I.1.4.a).
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [BalancedCategory C] [RibbonCategory C]

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- Turaev's trace, with values in the ground monoid. -/
noncomputable abbrev ribbonTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C := TauCeti.trace f

/-- The categorical dimension is the trace of the identity. -/
noncomputable def ribbonDimension (X : C) : 𝟙_ C ⟶ 𝟙_ C := ribbonTrace (𝟙 X)

/-- The explicit cup, twist, crossing and cap of I.(1.5.a). -/
theorem ribbonTrace_eq {X : C} (f : X ⟶ X) :
    ribbonTrace f = η_ X Xᘁ ≫ f ▷ Xᘁ ≫ BalancedCategory.twist.hom.app X ▷ Xᘁ ≫
      (β_ X Xᘁ).hom ≫ ε_ X Xᘁ :=
  (TauCeti.trace_eq_rightTrace f).trans (TauCeti.rightTrace_pivotalOfBalanced f)

/-- The reversed braiding carries the inverse of the original twist. -/
@[instance_reducible]
def mirrorBalanced (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [BalancedCategory C] : @BalancedCategory C _ _ (reverseBraiding C) :=
  @BalancedCategory.mk C _ _ (reverseBraiding C) (BalancedCategory.twist (C := C)).symm fun X Y ↦ by
    change BalancedCategory.twist.inv.app (X ⊗ Y) =
      (BalancedCategory.twist.inv.app X ⊗ₘ BalancedCategory.twist.inv.app Y) ≫
        (β_ Y X).inv ≫ (β_ X Y).inv
    let θ (U : C) : U ⟶ U := BalancedCategory.twist.inv.app U
    rw [BalancedCategory.twist_inv_tensor]
    exact ((BraidedCategory.braiding_inv_naturality_assoc (θ X) (θ Y) (β_ X Y).inv).trans
      (congrArg ((β_ Y X).inv ≫ ·) (BraidedCategory.braiding_inv_naturality (θ Y) (θ X)))).symm

/-- The mirror with these instances is ribbon for exactly the original chosen duality. -/
theorem mirror_ribbon (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [BalancedCategory C] [RibbonCategory C] :
    @RibbonCategory C _ _ (reverseBraiding C) _ (mirrorBalanced C) :=
  @RibbonCategory.mk C _ _ (reverseBraiding C) _ (mirrorBalanced C)
    (RibbonCategory.twist_inv_rightDual (C := C))

end Turaev94
