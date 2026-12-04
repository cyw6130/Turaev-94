/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.CableResolution

/-!
# Closing the unresolved cable against a natural two-strand operator

At a cut on the band, the straight closure takes the trace with the fixed
dual strand. The other closure first creates the moving pair, applies the
same exterior with the tensor product color, then caps the pair. Naturality
in that color carries the resolution from one side of the cut to the other.
-/

@[expose] public section

namespace Turaev94.ModularCategory

open CategoryTheory MonoidalCategory TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [Fintype I] [DecidableEq I] (F : ModularCategory K C I)

/-- The Kirby-weighted traces of the straight and band-summed closures of
a two-strand endomorphism agree when its exterior is natural in the cable
color. The moving object can have either of the two band orientations. -/
theorem sum_colorDim_scalarTrace_bent_cable (X : C)
    (T : tensorRight (Xᘁ) ⟶ tensorRight (Xᘁ)) :
    ∑ j, F.colorDim j * F.scalarTrace
      (cableCupEquiv K (F.obj j) X (F.obj j ⊗ X) (𝟙 _) ≫ T.app (F.obj j ⊗ X) ≫
        cableCapEquiv K (F.obj j) X (F.obj j ⊗ X) (𝟙 _)) =
      ∑ k, F.colorDim k * F.scalarTrace (T.app (F.obj k)) := by
  obtain ⟨n,g,f,res⟩ := F.exists_cable_resolution X
  let cup j := cableCupEquiv K (F.obj j) X (F.obj j ⊗ X) (𝟙 _)
  let cap j := cableCapEquiv K (F.obj j) X (F.obj j ⊗ X) (𝟙 _)
  have bendCup j k (a : Fin (n j k)) :
      cableCupEquiv K (F.obj j) X (F.obj k) (g j k a) = cup j ≫ g j k a ▷ (Xᘁ) := by
    simpa only [cup,cableCupEquiv,tensorRightHomLinearEquiv_apply,Category.id_comp] using
      (tensorRightHomEquiv_naturality (Y' := Xᘁ) (𝟙 (F.obj j ⊗ X)) (g j k a))
  have bendCap j k (a : Fin (n j k)) :
      cableCapEquiv K (F.obj j) X (F.obj k) (f j k a) = f j k a ▷ (Xᘁ) ≫ cap j := by
    let := pivotalOfBalanced (C := C)
    let := pivotalExactPairing X
    simpa only [cap,cableCapEquiv,tensorRightHomLinearEquiv_symm_apply,Category.comp_id] using
      (tensorRightHomEquiv_symm_naturality (Y := Xᘁ) (Y' := X) (f j k a) (𝟙 (F.obj j ⊗ X)))
  let term j k (a : Fin (n j k)) :=
    cableCapEquiv K (F.obj j) X (F.obj k) (f j k a) ≫
      cableCupEquiv K (F.obj j) X (F.obj k) (g j k a)
  have traceTerm j k (a : Fin (n j k)) : F.scalarTrace (term j k a ≫ T.app (F.obj k)) =
      F.scalarTrace (cup j ≫ T.app (F.obj j ⊗ X) ≫ (g j k a ≫ f j k a) ▷ (Xᘁ) ≫ cap j) := by
    have nat : g j k a ▷ (Xᘁ) ≫ T.app (F.obj k) = T.app (F.obj j ⊗ X) ≫ g j k a ▷ (Xᘁ) :=
      T.naturality (g j k a)
    dsimp only [term]
    rw [bendCap,bendCup,Category.assoc,Category.assoc _ _ (T.app _),nat]
    rw [F.scalarTrace_comp_comm,comp_whiskerRight]
    simp only [Category.assoc]
  have splitTrace j : (∑ k, ∑ a, F.scalarTrace (term j k a ≫ T.app (F.obj k))) =
      F.scalarTrace (cup j ≫ T.app (F.obj j ⊗ X) ≫ cap j) := by
    have whiskered := congrArg (fun z : F.obj j ⊗ X ⟶ F.obj j ⊗ X ↦ z ▷ (Xᘁ)) (res j)
    simp only [sum_whiskerRight,id_whiskerRight] at whiskered
    simp only [traceTerm,← F.scalarTrace_sum,← Preadditive.comp_sum,← Preadditive.sum_comp]
    rw [whiskered,Category.id_comp (cap j)]
  change (∑ j, F.colorDim j * F.scalarTrace (cup j ≫ T.app (F.obj j ⊗ X) ≫ cap j)) = _
  simp_rw [← splitTrace, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have weighted : ∑ j, F.colorDim j • ∑ a, term j k a = F.colorDim k • 𝟙 _ :=
    F.sum_colorDim_cableCap_comp_cableCup X n g f res k
  have trace := congrArg (fun z ↦ F.scalarTrace (z ≫ T.app (F.obj k))) weighted
  have straight : 𝟙 (F.obj k ⊗ Xᘁ) ≫ T.app (F.obj k) = T.app (F.obj k) :=
    Category.id_comp (T.app (F.obj k))
  simpa only [Preadditive.sum_comp, Linear.smul_comp, straight, F.scalarTrace_sum,
    F.scalarTrace_smul, Finset.mul_sum] using trace

end Turaev94.ModularCategory
