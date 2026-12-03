/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.Algebra.HopfAlgebra.Module.Dual
public import TauCeti.LinearAlgebra.Trace.Projective

/-!
# Finite projective representations

Turaev XI.1.3 takes left modules finite projective over the ground ring.
The tensor product carries the coproduct action and the unit the counit action.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti BialgebraModule
open scoped TensorProduct ModuleCat.Algebra

noncomputable section

universe u v
variable (K : Type u) [CommRing K] (A : Type v) [Ring A] [HopfAlgebra K A]

/-- A left representation with finite projective underlying ground module. -/
structure FiniteProjectiveRep where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [baseModule : Module K carrier]
  [action : Module A carrier]
  [tower : IsScalarTower K A carrier]
  [finite : Module.Finite K carrier]
  [projective : Module.Projective K carrier]

attribute [instance] FiniteProjectiveRep.addCommGroup FiniteProjectiveRep.baseModule
  FiniteProjectiveRep.action FiniteProjectiveRep.tower FiniteProjectiveRep.finite
  FiniteProjectiveRep.projective

instance : CoeSort (FiniteProjectiveRep K A) (Type u) := ⟨FiniteProjectiveRep.carrier⟩

namespace FiniteProjectiveRep

/-- The representation on the ground ring through the counit. -/
def trivial : FiniteProjectiveRep K A where
  carrier := Trivial K A
  projective := Module.Projective.of_equiv' (trivialEquiv K A).symm

/-- Tensor product of representations with the coproduct action. -/
def tensor (M N : FiniteProjectiveRep K A) : FiniteProjectiveRep K A where
  carrier := Tensor K A M N
  projective := Module.Projective.of_equiv' (tensorEquiv K A M N).symm

/-- The contragredient action on the ground-module dual. -/
def dual (M : FiniteProjectiveRep K A) : FiniteProjectiveRep K A where
  carrier := Dual K A M
  projective := Module.Projective.of_equiv' (dualEquiv K A M).symm

/-- Forget the finiteness and projectivity witnesses. -/
abbrev underlying (M : FiniteProjectiveRep K A) := ModuleCat.of A M.carrier

instance : Category (FiniteProjectiveRep K A) :=
  inferInstanceAs (Category (InducedCategory (ModuleCat A) (underlying K A)))

instance : Preadditive (FiniteProjectiveRep K A) :=
  inferInstanceAs (Preadditive (InducedCategory (ModuleCat A) (underlying K A)))

instance : Linear K (FiniteProjectiveRep K A) :=
  inferInstanceAs (Linear K (InducedCategory (ModuleCat A) (underlying K A)))

/-- Keep the ground module and restrict each intertwiner to its ground scalars. -/
def forgetToBase : FiniteProjectiveRep K A ⥤ ModuleCat K where
  obj X := ModuleCat.of K X.carrier
  map f := ModuleCat.ofHom (f.hom.hom.restrictScalars K)

instance : (forgetToBase K A).Faithful where
  map_injective h := InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x))

instance : (forgetToBase K A).Additive where
  map_add := rfl

instance : (forgetToBase K A).Linear K where
  map_smul f r := by
    ext x
    change algebraMap K A r • f.hom.hom x = r • f.hom.hom x
    exact IsScalarTower.algebraMap_smul A r _

variable {K A}

/-- Bundle an intertwiner as a morphism in the representation category. -/
abbrev ofHom {X Y : FiniteProjectiveRep K A} (f : X →ₗ[A] Y) : X ⟶ Y :=
  InducedCategory.homMk (ModuleCat.ofHom f)

/-- An equivariant linear equivalence gives an isomorphism of representations. -/
def repIso {X Y : FiniteProjectiveRep K A} (e : X ≃ₗ[A] Y) : X ≅ Y where
  hom := ofHom e.toLinearMap
  inv := ofHom e.symm.toLinearMap
  hom_inv_id := InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext e.symm_apply_apply))
  inv_hom_id := InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext e.apply_symm_apply))

variable (K A)

/-- The structural morphisms induced by reassociation and scalar multiplication. -/
instance : MonoidalCategoryStruct (FiniteProjectiveRep K A) where
  tensorObj := tensor K A
  whiskerLeft _ _ _ g := ofHom (tensorMap K A LinearMap.id g.hom.hom)
  whiskerRight f _ := ofHom (tensorMap K A f.hom.hom LinearMap.id)
  tensorHom f g := ofHom (tensorMap K A f.hom.hom g.hom.hom)
  tensorUnit := trivial K A
  associator M N P := repIso (assoc K A M N P)
  leftUnitor M := repIso (lid K A M)
  rightUnitor M := repIso (rid K A M)

/-- Tensor and unit comparisons for the faithful functor to ground modules. -/
def inducingData : Monoidal.InducingFunctorData (forgetToBase K A) where
  μIso M N := (tensorEquiv K A M N).symm.toModuleIso
  whiskerLeft_eq _ _ _ g := by
    ext x
    exact (LinearEquiv.eq_symm_apply _).mpr (tensorEquiv_tensorMap K A LinearMap.id g.hom.hom x)
  whiskerRight_eq f _ := by
    ext x
    exact (LinearEquiv.eq_symm_apply _).mpr (tensorEquiv_tensorMap K A f.hom.hom LinearMap.id x)
  tensorHom_eq f g := by
    ext x
    exact (LinearEquiv.eq_symm_apply _).mpr (tensorEquiv_tensorMap K A f.hom.hom g.hom.hom x)
  εIso := (trivialEquiv K A).symm.toModuleIso
  associator_eq M N P := by
    ext x
    exact (LinearEquiv.eq_symm_apply _).mpr (tensorEquiv_assoc K A M N P x)
  leftUnitor_eq M := by
    ext x
    exact lid_apply K A M x
  rightUnitor_eq M := by
    ext x
    exact rid_apply K A M x

instance : MonoidalCategory (FiniteProjectiveRep K A) :=
  Monoidal.induced (forgetToBase K A) (inducingData K A)

instance : (forgetToBase K A).Monoidal :=
  Monoidal.fromInducedMonoidal (forgetToBase K A) (inducingData K A)

instance : MonoidalPreadditive (FiniteProjectiveRep K A) :=
  monoidalPreadditive_of_faithful (forgetToBase K A)

instance : MonoidalLinear K (FiniteProjectiveRep K A) :=
  MonoidalLinear.ofFaithful K (forgetToBase K A)

end FiniteProjectiveRep

end

end Turaev94
