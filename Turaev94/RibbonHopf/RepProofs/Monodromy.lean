/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Purification
public import Turaev94.RibbonHopf.RepProofs.Ribbon

/-!
# The Hopf-link matrix on finite projective representations
-/

@[expose] public section

namespace Turaev94.FiniteProjectiveRep

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open scoped TensorProduct

variable {K A I : Type*} [CommRing K] [Ring A] [HopfAlgebra K A] [Fintype I] [DecidableEq I]
  {H : RibbonHopfAlgebra K A} (D : ModularHopfAlgebra H I)

theorem quantumTrace_monodromy (H : RibbonHopfAlgebra K A) (X Y : FiniteProjectiveRep K A) :
    letI := braidedCategory H.toQuasitriangularHopfAlgebra
    H.quantumTrace ((β_ X Y).hom ≫ (β_ Y X).hom).hom.hom = monodromyTrace H X Y := by
  let _ := braidedCategory H.toQuasitriangularHopfAlgebra
  let m : X ⊗ Y ⟶ X ⊗ Y := (β_ X Y).hom ≫ (β_ Y X).hom
  let _ : Module.Projective K (Tensor K A X Y) := (X ⊗ Y).projective
  let E := tensorEquiv K A X Y
  let F : Module.End K (Tensor K A X Y) :=
    Algebra.lsmul K K (Tensor K A X Y) H.pivotalElement ∘ₗ m.hom.hom.restrictScalars K
  change LinearMap.projectiveTrace K (Tensor K A X Y) F = _
  rw [← LinearMap.projectiveTrace_conj F E]
  unfold monodromyTrace RibbonHopfAlgebra.weightedTrace
  congr 1
  apply LinearMap.ext
  intro z
  change E (H.pivotalElement • crossing H.toQuasitriangularHopfAlgebra Y X
    (crossing H.toQuasitriangularHopfAlgebra X Y (E.symm z))) = _
  rw [tensorEquiv_smul, tensorEquiv_crossing_crossing, LinearEquiv.apply_symm_apply]
  rfl

/-- Scalar linearity of the quantum trace on underlying ground endomorphisms. -/
theorem weightedTrace_smul (H : RibbonHopfAlgebra K A) {M : Type*} [AddCommGroup M] [Module K M]
    [Module.Finite K M] [Module.Projective K M] (ρ : A →ₐ[K] Module.End K M) (k : K)
    (f : M →ₗ[K] M) : H.weightedTrace ρ (k • f) = k * H.weightedTrace ρ f := by
  simp only [RibbonHopfAlgebra.weightedTrace, LinearMap.comp_smul, map_smul, smul_eq_mul]

/-- Scalars acting identically on a color agree, by invertibility of the monodromy matrix. -/
theorem color_scalar_injective (i : I) {k l : K} (h : ∀ x : D.obj i, k • x = l • x) :
    k = l := by
  classical
  let S := Matrix.of fun i j => monodromyTrace H (D.obj i) (D.obj j)
  have row : k • S i = l • S i := by
    funext j
    change k * monodromyTrace H (D.obj i) (D.obj j) = l * monodromyTrace H (D.obj i) (D.obj j)
    unfold monodromyTrace
    rw [← weightedTrace_smul, ← weightedTrace_smul]
    congr 1
    ext z
    change k • (_ : D.obj i ⊗[K] D.obj j) = l • _
    suffices ht : ∀ w : D.obj i ⊗[K] D.obj j, k • w = l • w from ht _
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul x y => rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', h]
    | add a b ha hb => rw [smul_add, smul_add, ha, hb]
  apply D.modular.mul_left_inj.mp
  have hd := congrArg (fun r => (S.updateRow i r).det) row
  simpa only [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self] using hd

end Turaev94.FiniteProjectiveRep
