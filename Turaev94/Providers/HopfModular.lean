/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.Purification
import Turaev94.RibbonHopf.RepProofs.Closure
import Turaev94.RibbonHopf.RepProofs.Monodromy
import Turaev94.RibbonHopf.RepProofs.Subcategory

/-!
# Provider for `Turaev94.ModularHopfAlgebra.exists_quasimodular_rep`
-/

@[expose] public section

namespace Turaev94.Providers.HopfModular

open CategoryTheory MonoidalCategory ExactPairing TauCeti BialgebraModule
open FiniteProjectiveRep
open scoped TensorProduct

public theorem result {K A I : Type*} [CommRing K] [Ring A]
    [HopfAlgebra K A] [Fintype I] [DecidableEq I] {H : RibbonHopfAlgebra K A}
    (D : ModularHopfAlgebra H I) :
    ∃ (_ : D.quasidominatedObjects.IsMonoidal),
      let C := D.QuasidominatedRep
      ∃ (_ : BraidedCategory C) (_ : RigidCategory C) (_ : BalancedCategory C) (_ : RibbonCategory C),
      (∀ (X Y : C) (x : X.obj) (y : Y.obj),
        tensorEquiv K A Y.obj X.obj ((β_ X Y).hom.hom.hom.hom (tmul K A x y)) =
          TensorProduct.comm K X.obj Y.obj
            (tensorPairAction K A X.obj Y.obj H.rMatrix.val (x ⊗ₜ[K] y))) ∧
      (∀ (X : C) (x : X.obj), (BalancedCategory.twist.hom.app X).hom.hom.hom x =
        H.universalTwist.val • x) ∧
      (∀ X : C, ∃ e : (Xᘁ : C).obj ≃ₗ[A] Dual K A X.obj,
        ∀ (φ : (Xᘁ : C).obj) (x : X.obj),
          trivialEquiv K A ((ε_ X Xᘁ).hom.hom.hom (tmul K A φ x)) = dualEquiv K A X.obj (e φ) x) ∧
      ∃ Q : QuasimodularCategory K C I,
        (∀ i, Q.obj i = D.color i) ∧ Q.unitColor = D.unitColor := by
  classical
  let _ := FiniteProjectiveRep.braidedCategory H.toQuasitriangularHopfAlgebra
  let _ := FiniteProjectiveRep.rigidCategory (K := K) (A := A)
  let _ := FiniteProjectiveRep.balancedCategory H
  let _ := FiniteProjectiveRep.ribbonCategory H
  have htr := FiniteProjectiveRep.ribbonTrace_eq_quantumTrace H
  let _ := D.quasidominated_isMonoidal htr
  have hc (i : I) : ∃ j, Nonempty (D.obj j ≅ (D.obj i)ᘁ) := by
    obtain ⟨j, ⟨e⟩⟩ := D.dual_closed i
    exact ⟨j, ⟨repIso e⟩⟩
  let P := D.quasidominatedObjects
  have hd : ∀ X, P X → P Xᘁ := fun _ => D.quasidominates_rightDual htr hc
  let _ := RibbonSubcategory.rigidCategory P hd
  let _ := RibbonSubcategory.balancedCategory P
  let _ := RibbonSubcategory.ribbonCategory P hd
  refine ⟨‹D.quasidominatedObjects.IsMonoidal›, inferInstance, ‹RigidCategory P.FullSubcategory›,
    ‹BalancedCategory P.FullSubcategory›, ‹RibbonCategory P.FullSubcategory›, ?_, fun _ _ => rfl,
    ?_, ?_⟩
  · intro X Y x y
    exact (tensorEquiv_crossing H.toQuasitriangularHopfAlgebra X.obj Y.obj
      (tmul K A x y)).trans (by rw [tensorEquiv_tmul])
  · intro X
    refine ⟨LinearEquiv.refl A _, fun φ x => ?_⟩
    exact (congrArg (trivialEquiv K A) (dualEval_tmul K A X.obj φ x)).trans
      ((trivialEquiv K A).apply_symm_apply _)
  · choose d e using hc
    let F : TuraevColors K P.FullSubcategory I := {
      obj := D.color
      unitColor := D.unitColor
      unit_eq := ObjectProperty.FullSubcategory.ext D.unit_eq
      dual := d
      dualIso := fun i => P.isoMk (e i).some
      schur := fun i => by
        constructor
        · intro k l h
          apply color_scalar_injective D i
          intro x
          have he := congrArg (fun a : End (D.color i) => a.asHom.hom.hom.hom x) h
          change algebraMap K A k • x = algebraMap K A l • x at he
          simpa only [IsScalarTower.algebraMap_smul] using he
        · intro a
          obtain ⟨k, hk⟩ := D.schur i a.asHom.hom.hom.hom
          refine ⟨k, End.ext (ObjectProperty.hom_ext _ (FiniteProjectiveRep.hom_ext ?_))⟩
          intro x
          change algebraMap K A k • x = _
          rw [IsScalarTower.algebraMap_smul]
          exact (hk x).symm }
    refine ⟨{ F with quasidominates := ?_, nondegenerate := ?_ }, fun _ => rfl, rfl⟩
    · intro X
      exact RibbonSubcategory.quasidominatedBy_fullSubcategory P hd X
        ((D.quasidominates_iff htr X.obj).mp X.property)
    · have hS : F.hopfLinkMatrix = Matrix.of (fun i j => monodromyTrace H (D.obj i) (D.obj j)) := by
        ext i j
        let m := (β_ (D.color i) (D.color j)).hom ≫ (β_ (D.color j) (D.color i)).hom
        change F.scalarTrace m = monodromyTrace H (D.obj i) (D.obj j)
        apply F.unitSchur.injective
        rw [F.algebraMap_scalarTrace]
        apply End.ext
        apply ObjectProperty.hom_ext
        change (ribbonTrace m).hom = monodromyTrace H (D.obj i) (D.obj j) • 𝟙 _
        rw [RibbonSubcategory.ribbonTrace_hom, htr, ← quantumTrace_monodromy]
        rfl
      rw [hS]
      exact D.modular

end Turaev94.Providers.HopfModular
