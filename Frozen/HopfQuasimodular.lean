/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.RibbonHopf.Quasimodular
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient

import Turaev94.Providers.HopfQuasimodular

/-!
# Purification of a quasimodular category
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti

theorem QuasimodularCategory.exists_modular_quotient {K C I : Type*} [CommRing K] [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
    [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
    [Fintype I] [DecidableEq I] (Q : QuasimodularCategory K C I) :
    ∃ J : MonoidalIdeal C, J.toMorphismIdeal = negligibleIdeal C ∧
      ∃ (_ : BraidedCategory (MonoidalQuotient J)) (_ : RigidCategory (MonoidalQuotient J))
        (_ : BalancedCategory (MonoidalQuotient J)) (_ : RibbonCategory (MonoidalQuotient J)),
      let π := toMonoidalQuotient J
      (∀ X Y : C, π.map (β_ X Y).hom = (β_ (π.obj X) (π.obj Y)).hom) ∧
      (∀ X : C, π.map (BalancedCategory.twist.hom.app X) = BalancedCategory.twist.hom.app (π.obj X)) ∧
      (∀ X : C, ∃ e : (π.obj X)ᘁ ≅ π.obj Xᘁ,
        e.hom ▷ π.obj X ≫ π.map (ε_ X Xᘁ) = ε_ (π.obj X) (π.obj X)ᘁ ∧
        π.map (η_ X Xᘁ) ≫ π.obj X ◁ e.inv = η_ (π.obj X) (π.obj X)ᘁ) ∧
      ∃ F : ModularCategory K (MonoidalQuotient J) I,
        (∀ i, F.obj i = π.obj (Q.obj i)) ∧ F.unitColor = Q.unitColor ∧ F.dual = Q.dual ∧
        (Nontrivial K → ∀ i j, Nonempty (F.obj i ≅ F.obj j) → i = j) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.HopfQuasimodular.result Q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
