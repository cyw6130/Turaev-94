/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Representation

/-!
# Calculating with tensor morphisms of representations
-/

@[expose] public section

namespace Turaev94.FiniteProjectiveRep

open CategoryTheory MonoidalCategory TauCeti BialgebraModule
open scoped TensorProduct

noncomputable section

variable {K A : Type*} [CommRing K] [Ring A] [HopfAlgebra K A]

theorem hom_ext {X Y : FiniteProjectiveRep K A} {f g : X ⟶ Y}
    (h : ∀ x, f.hom.hom x = g.hom.hom x) : f = g :=
  InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext h))

theorem tensor_hom_ext {X Y Z : FiniteProjectiveRep K A} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x y, f.hom.hom (tmul K A x y) = g.hom.hom (tmul K A x y)) : f = g :=
  InducedCategory.hom_ext (ModuleCat.hom_ext (Tensor.ext h))

variable {M N : Type*} [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [AddCommGroup N] [Module K N] [Module A N] [IsScalarTower K A N]
    {ι : Type*}

theorem sum_tmul (s : Finset ι) (f : ι → M) (n : N) :
    tmul K A (∑ i ∈ s, f i) n = ∑ i ∈ s, tmul K A (f i) n := by
  apply (tensorEquiv K A M N).injective
  simp [TensorProduct.sum_tmul]

theorem tmul_sum (s : Finset ι) (m : M) (f : ι → N) :
    tmul K A m (∑ i ∈ s, f i) = ∑ i ∈ s, tmul K A m (f i) := by
  apply (tensorEquiv K A M N).injective
  simp [TensorProduct.tmul_sum]

end

end Turaev94.FiniteProjectiveRep
