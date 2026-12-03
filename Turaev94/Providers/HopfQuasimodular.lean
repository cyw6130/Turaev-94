/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient
public import Turaev94.RibbonHopf.Quasimodular
import Turaev94.RibbonHopf.QuotientProofs.Colors
import Turaev94.RibbonHopf.QuotientProofs.Ribbon

/-!
# Purification of a quasimodular category

The quotient by the trace radical preserves the color endomorphism rings and the
Hopf-link matrix, and turns quasidomination into domination (Turaev XI.4.3.2).
-/

@[expose] public section

namespace Turaev94.Providers.HopfQuasimodular

open CategoryTheory MonoidalCategory ExactPairing TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
  (Q : QuasimodularCategory K C I)

variable (C) in
private abbrev projection := toMonoidalQuotient (negligibleMonoidalIdeal C)

omit [MonoidalLinear K C] in
private theorem map_scalar (X : C) (k : K) :
    (projection C).map ((algebraMap K (End X) k).asHom) =
      (algebraMap K (End ((projection C).obj X)) k).asHom := by
  simp only [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom,
    Functor.map_smul]
  exact congrArg (k • ·) ((projection C).map_id X)

private theorem quotient_schur (i : I) :
    Function.Bijective (algebraMap K (End ((projection C).obj (Q.obj i)))) := by
  constructor
  · intro a b hab
    apply (Q.schur i).injective
    apply End.ext
    apply sub_eq_zero.mp
    apply Q.eq_zero_of_negligible
    apply ((negligibleIdeal C).quotientFunctor_map_eq_iff).mp
    change (projection C).map _ = (projection C).map _
    rw [map_scalar, map_scalar, hab]
  · intro f
    obtain ⟨g, hg⟩ := (projection C).map_surjective f.asHom
    obtain ⟨k, hk⟩ := (Q.schur i).surjective (End.of g)
    refine ⟨k, End.ext ?_⟩
    rw [← map_scalar, hk]
    exact hg

private noncomputable def quotientFamily :
    TuraevFamily K (MonoidalQuotient (negligibleMonoidalIdeal C)) I where
  obj i := (projection C).obj (Q.obj i)
  unitColor := Q.unitColor
  unit_eq := congrArg (projection C).obj Q.unit_eq
  dual := Q.dual
  dualIso i := (projection C).mapIso (Q.dualIso i)
  schur := quotient_schur Q
  dominates X := by
    obtain ⟨n, s, g, f, h⟩ := Q.quasidominates X.as
    refine ⟨n, s, fun r ↦ (projection C).map (g r), fun r ↦ (projection C).map (f r), ?_⟩
    calc
      _ = ∑ r, (projection C).map (g r ≫ f r) :=
        Finset.sum_congr rfl fun r _ ↦ ((projection C).map_comp (g r) (f r)).symm
      _ = (projection C).map (∑ r, g r ≫ f r) := ((projection C).map_sum _ _).symm
      _ = (projection C).map (𝟙 X.as) := ((negligibleIdeal C).quotientFunctor_map_eq_iff.mpr h).symm
      _ = _ := (projection C).map_id X.as

private theorem quotient_hopfLinkMatrix : (quotientFamily Q).hopfLinkMatrix = Q.hopfLinkMatrix := by
  ext i j
  let m := (β_ (Q.obj i) (Q.obj j)).hom ≫ (β_ (Q.obj j) (Q.obj i)).hom
  change (quotientFamily Q).scalarTrace ((projection C).map m) = Q.scalarTrace m
  apply (quotientFamily Q).unitSchur.injective
  rw [(quotientFamily Q).algebraMap_scalarTrace]
  apply End.ext
  change ribbonTrace ((projection C).map m) =
    (algebraMap K (End ((projection C).obj (𝟙_ C))) (Q.scalarTrace m)).asHom
  rw [← RibbonQuotient.map_ribbonTrace, ← map_scalar, Q.algebraMap_scalarTrace]

/-- Turaev XI.4.3.2 with the induced ribbon structure and the original color labels. -/
public theorem result :
    ∃ J : MonoidalIdeal C, J.toMorphismIdeal = negligibleIdeal C ∧
      ∃ (_ : BraidedCategory (MonoidalQuotient J)) (_ : RigidCategory (MonoidalQuotient J))
        (_ : BalancedCategory (MonoidalQuotient J)) (_ : RibbonCategory (MonoidalQuotient J)),
      let π := toMonoidalQuotient J
      (∀ X Y : C, π.map (β_ X Y).hom = (β_ (π.obj X) (π.obj Y)).hom) ∧
      (∀ X : C, π.map (BalancedCategory.twist.hom.app X) =
        BalancedCategory.twist.hom.app (π.obj X)) ∧
      (∀ X : C, ∃ e : (π.obj X)ᘁ ≅ π.obj Xᘁ,
        e.hom ▷ π.obj X ≫ π.map (ε_ X Xᘁ) = ε_ (π.obj X) (π.obj X)ᘁ ∧
        π.map (η_ X Xᘁ) ≫ π.obj X ◁ e.inv = η_ (π.obj X) (π.obj X)ᘁ) ∧
      ∃ F : ModularCategory K (MonoidalQuotient J) I,
        (∀ i, F.obj i = π.obj (Q.obj i)) ∧ F.unitColor = Q.unitColor ∧ F.dual = Q.dual ∧
        (Nontrivial K → ∀ i j, Nonempty (F.obj i ≅ F.obj j) → i = j) := by
  refine ⟨negligibleMonoidalIdeal C, rfl, inferInstance, inferInstance, inferInstance,
    inferInstance, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro X
    refine ⟨Iso.refl _, ?_, ?_⟩
    · simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      rfl
    · rw [Iso.refl_inv,
        MonoidalCategory.whiskerLeft_id ((projection C).obj X) (((projection C).obj X)ᘁ)]
      exact Category.comp_id _
  · let F : ModularCategory K (MonoidalQuotient (negligibleMonoidalIdeal C)) I :=
      { quotientFamily Q with
        nondegenerate := (quotient_hopfLinkMatrix Q) ▸ Q.nondegenerate }
    refine ⟨F, fun _ ↦ rfl, rfl, rfl, ?_⟩
    intro _ i j ⟨e⟩
    exact F.eq_of_color_iso e

end Turaev94.Providers.HopfQuasimodular
