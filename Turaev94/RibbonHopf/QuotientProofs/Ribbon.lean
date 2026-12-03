/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonCategories.Basic
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient

/-!
# Ribbon structure on a quotient by a tensor ideal

All structural morphisms are the classes of the chosen morphisms in the source.
-/

@[expose] public section

namespace Turaev94.RibbonQuotient

open CategoryTheory MonoidalCategory ExactPairing TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] (J : MonoidalIdeal C)

/-- The braiding on the tensor ideal quotient. -/
noncomputable instance [BraidedCategory C] : BraidedCategory (MonoidalQuotient J) where
  braiding X Y := (toMonoidalQuotient J).mapIso (β_ X.as Y.as)
  braiding_naturality_right X _ _ f := by
    obtain ⟨f, rfl⟩ := (toMonoidalQuotient J).map_surjective f
    exact congrArg (toMonoidalQuotient J).map (BraidedCategory.braiding_naturality_right X.as f)
  braiding_naturality_left f Z := by
    obtain ⟨f, rfl⟩ := (toMonoidalQuotient J).map_surjective f
    exact congrArg (toMonoidalQuotient J).map (BraidedCategory.braiding_naturality_left f Z.as)
  hexagon_forward X Y Z :=
    congrArg (toMonoidalQuotient J).map (BraidedCategory.hexagon_forward X.as Y.as Z.as)
  hexagon_reverse X Y Z :=
    congrArg (toMonoidalQuotient J).map (BraidedCategory.hexagon_reverse X.as Y.as Z.as)

/-- The cup and cap in the quotient are images of the given pairing. -/
@[instance_reducible]
noncomputable def exactPairing (X Y : C) [ExactPairing X Y] :
    ExactPairing ((toMonoidalQuotient J).obj X) ((toMonoidalQuotient J).obj Y) where
  coevaluation' := (toMonoidalQuotient J).map (η_ X Y)
  evaluation' := (toMonoidalQuotient J).map (ε_ X Y)
  coevaluation_evaluation' :=
    congrArg (toMonoidalQuotient J).map (ExactPairing.coevaluation_evaluation X Y)
  evaluation_coevaluation' :=
    congrArg (toMonoidalQuotient J).map (ExactPairing.evaluation_coevaluation X Y)

/-- The quotient inherits the chosen right and left duals. -/
noncomputable instance [RigidCategory C] : RigidCategory (MonoidalQuotient J) where
  rightDual X := @HasRightDual.mk _ _ _ X _ (exactPairing J X.as (X.as)ᘁ)
  leftDual X := @HasLeftDual.mk _ _ _ X _ (exactPairing J (ᘁ(X.as)) X.as)

variable [BraidedCategory C] [BalancedCategory C]

/-- The twist in the quotient is induced by the twist in the source. -/
noncomputable instance : BalancedCategory (MonoidalQuotient J) where
  twist := NatIso.ofComponents
    (fun X ↦ (toMonoidalQuotient J).mapIso (BalancedCategory.twist.app X.as)) (by
      intro X Y f
      obtain ⟨f, rfl⟩ := (toMonoidalQuotient J).map_surjective f
      exact congrArg (toMonoidalQuotient J).map (BalancedCategory.twist.hom.naturality f))
  twist_tensor X Y := by
    have h := BalancedCategory.twist_tensor X.as Y.as
    rw [tensorHom_def] at h
    exact congrArg (toMonoidalQuotient J).map h

variable [RigidCategory C] [RibbonCategory C]

/-- Compatibility of twist and duality passes to classes of morphisms. -/
instance : RibbonCategory (MonoidalQuotient J) where
  twist_rightDual X :=
    congrArg (toMonoidalQuotient J).map (RibbonCategory.twist_rightDual X.as)

/-- Purification preserves the cup–twist–braiding–cap formula for the trace. -/
theorem map_ribbonTrace {X : C} (f : X ⟶ X) :
    (toMonoidalQuotient J).map (ribbonTrace f) = ribbonTrace ((toMonoidalQuotient J).map f) := by
  rw [ribbonTrace_eq, ribbonTrace_eq]
  rfl

end Turaev94.RibbonQuotient
