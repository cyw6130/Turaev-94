/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.RepProofs.Trace
public import Turaev94.RibbonHopf.Purification
public import Turaev94.RibbonHopf.RepProofs.Domination

/-!
# Comparing quantum and categorical trace radicals
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open FiniteProjectiveRep
open scoped TensorProduct

variable {K A I : Type*} [CommRing K] [Ring A] [HopfAlgebra K A] [Fintype I] [DecidableEq I]
  {H : RibbonHopfAlgebra K A} (D : ModularHopfAlgebra H I)

namespace FiniteProjectiveRep

/-- The additive identification of intertwiners with representation morphisms. -/
def intertwinerEquiv (X Y : FiniteProjectiveRep K A) : (X →ₗ[A] Y) ≃+ (X ⟶ Y) where
  toFun := ofHom
  invFun f := f.hom.hom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem scalar_unit_injective :
    Function.Injective (fun k : K => k • 𝟙 (𝟙_ (FiniteProjectiveRep K A))) := by
  intro k l h
  let one := (trivialEquiv K A).symm 1
  have he := congrArg (fun f : 𝟙_ (FiniteProjectiveRep K A) ⟶ 𝟙_ _ =>
    trivialEquiv K A (f.hom.hom one)) h
  change trivialEquiv K A (algebraMap K A k • one) =
    trivialEquiv K A (algebraMap K A l • one) at he
  simpa only [IsScalarTower.algebraMap_smul, map_smul, one, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one] using he

end FiniteProjectiveRep

namespace ModularHopfAlgebra

section Comparison

variable [BraidedCategory (FiniteProjectiveRep K A)] [RigidCategory (FiniteProjectiveRep K A)]
  [BalancedCategory (FiniteProjectiveRep K A)] [RibbonCategory (FiniteProjectiveRep K A)]
  (htr : ∀ (X : FiniteProjectiveRep K A) (f : X ⟶ X),
    ribbonTrace f = H.quantumTrace f.hom.hom • 𝟙 (𝟙_ (FiniteProjectiveRep K A)))

include htr in
theorem isNegligibleMorphism_iff {X Y : FiniteProjectiveRep K A} (f : X ⟶ Y) :
    IsNegligibleMorphism f ↔ ∀ g : Y →ₗ[A] X, H.quantumTrace (g ∘ₗ f.hom.hom) = 0 := by
  constructor
  · intro h g
    have ht := h (ofHom g)
    change ribbonTrace (f ≫ ofHom g) = 0 at ht
    rw [htr] at ht
    apply scalar_unit_injective (A := A) (K := K)
    simp only [zero_smul]
    exact ht
  · intro h g
    change ribbonTrace (f ≫ g) = 0
    rw [htr, show (f ≫ g).hom.hom = g.hom.hom ∘ₗ f.hom.hom from rfl, h, zero_smul]

include htr in
theorem quasidominates_iff (X : FiniteProjectiveRep K A) :
    D.Quasidominates X ↔ QuasidominatedBy D.obj X := by
  constructor
  · rintro ⟨n, s, g, f, h⟩
    refine ⟨n, s, fun i => ofHom (g i), fun i => ofHom (f i), ?_⟩
    apply (isNegligibleMorphism_iff htr _).mpr
    have he := map_sum (intertwinerEquiv X X) (fun i => f i ∘ₗ g i) Finset.univ
    change (ofHom (∑ i, f i ∘ₗ g i) : X ⟶ X) = ∑ i, ofHom (g i) ≫ ofHom (f i) at he
    rw [← he]
    exact h
  · rintro ⟨n, s, g, f, h⟩
    refine ⟨n, s, fun i => (g i).hom.hom, fun i => (f i).hom.hom, ?_⟩
    have he := map_sum (intertwinerEquiv X X).symm (fun i => g i ≫ f i) Finset.univ
    change (∑ i, g i ≫ f i).hom.hom = ∑ i, (f i).hom.hom ∘ₗ (g i).hom.hom at he
    rw [← he]
    exact (isNegligibleMorphism_iff htr _).mp h

end Comparison

end ModularHopfAlgebra

end Turaev94
