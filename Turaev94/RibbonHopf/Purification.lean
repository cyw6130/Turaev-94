/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Basic
public import Turaev94.RibbonHopf.Quasimodular
public import Turaev94.RibbonHopf.Representation
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Modular Hopf algebras and their quasidominated representations

Turaev XI.5.1–5.3 defines the distinguished modules and the full
subcategory quasidominated by them. The trace pairing uses the projective
trace over the ground ring throughout.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti
open scoped TensorProduct ModuleCat.Algebra

universe u v w
variable (K : Type u) [CommRing K] (A : Type v) [Ring A] [HopfAlgebra K A]

variable {K A} (H : RibbonHopfAlgebra K A)

open BialgebraModule

/-- Vanishing against every A-linear endomorphism, as in Turaev XI.5.1. -/
def isNegligibleModule (Z : FiniteProjectiveRep K A) : Prop :=
  ∀ f : Z →ₗ[A] Z, H.quantumTrace f = 0

/-- Quantum trace of the actual two-factor monodromy operator. -/
noncomputable def monodromyTrace (X Y : FiniteProjectiveRep K A) : K :=
  H.weightedTrace (tensorAction K A X Y)
    (tensorPairAction K A X Y (TensorLeg.flip K A H.rMatrix.val * H.rMatrix.val))

variable (I : Type w) [Fintype I] [DecidableEq I]

/-- A finite family of scalar simple representations with the four properties
of Turaev XI.5.2. Repeated summands and an empty sum are allowed. -/
structure ModularHopfAlgebra where
  obj : I → FiniteProjectiveRep K A
  schur (i : I) (f : obj i →ₗ[A] obj i) : ∃ k : K, ∀ x, f x = k • x
  unitColor : I
  unit_eq : obj unitColor = FiniteProjectiveRep.trivial K A
  dual_closed (i : I) : ∃ j, Nonempty (obj j ≃ₗ[A] Dual K A (obj i))
  decompose (i j : I) : ∃ (n : ℕ) (s : Fin n → I) (Z : FiniteProjectiveRep K A),
    isNegligibleModule H Z ∧
      Nonempty (Tensor K A (obj i) (obj j) ≃ₗ[A] ((r : Fin n) → obj (s r)) × Z)
  modular : IsUnit (Matrix.of fun i j ↦ monodromyTrace H (obj i) (obj j)).det

namespace ModularHopfAlgebra

variable {I H}

/-- Quasidomination in Turaev XI.4.3. The error in the color resolution pairs
to zero with every endomorphism of the representation. -/
def Quasidominates (D : ModularHopfAlgebra H I) (X : FiniteProjectiveRep K A) : Prop :=
  ∃ (n : ℕ) (s : Fin n → I)
    (g : ∀ r, X →ₗ[A] D.obj (s r)) (f : ∀ r, D.obj (s r) →ₗ[A] X),
    ∀ h : X →ₗ[A] X, H.quantumTrace (h ∘ₗ (LinearMap.id - ∑ r, f r ∘ₗ g r)) = 0

variable (D : ModularHopfAlgebra H I)

/-- Quasidomination as an object property of the representation category. -/
def quasidominatedObjects : ObjectProperty (FiniteProjectiveRep K A) := D.Quasidominates

/-- The full subcategory in XI.5.3, with all intertwiners as morphisms. -/
abbrev QuasidominatedRep := D.quasidominatedObjects.FullSubcategory

/-- The inclusion of quasidominated objects in the representation category. -/
abbrev inclusion : D.QuasidominatedRep ⥤ FiniteProjectiveRep K A := D.quasidominatedObjects.ι

/-- Each color resolves its own identity in one summand. -/
def color (i : I) : D.QuasidominatedRep := by
  refine ⟨D.obj i, 1, fun _ ↦ i, fun _ ↦ LinearMap.id, fun _ ↦ LinearMap.id, ?_⟩
  intro f
  simp only [LinearMap.comp_id, Fin.sum_univ_one, sub_self, LinearMap.comp_zero,
    LinearMap.restrictScalars_zero, RibbonHopfAlgebra.quantumTrace, RibbonHopfAlgebra.weightedTrace, LinearMap.comp_zero, map_zero]

end ModularHopfAlgebra

end Turaev94
