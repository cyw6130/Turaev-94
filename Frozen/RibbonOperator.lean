/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Generators
public import Turaev94.RibbonGraphs.Juxtaposition
public import Mathlib.CategoryTheory.Monoidal.Functor

import Turaev94.Providers.RibbonOperator

/-!
# The geometric ribbon graph category and its operator functor (I.2.3, I.2.5)
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

universe u v

theorem exists_ribbonGraph_operator (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] :
    let R := RibbonGraphCat C
    ∃ cat : Category.{max u v} R, letI := cat
    ∃ same : ∀ s t : R, cat.toQuiver.Hom s t = RibbonGraphHom C s t,
    let arrow (s t : R) (g : RibbonGraphHom C s t) : cat.toQuiver.Hom s t :=
      cast (same s t).symm g
    (∀ s : R, arrow s s (verticalTangle s).val.isotopyClass = 𝟙 s) ∧
    (∀ (r s t : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t),
      (∃ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L)) ∧
      ∀ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L) →
        arrow r t L.isotopyClass = arrow r s G.isotopyClass ≫ arrow s t H.isotopyClass) ∧
    (∀ (other : Category.{max u v} R)
      (sameHom : ∀ s t : R, other.toQuiver.Hom s t = RibbonGraphHom C s t),
      let lift (s t : R) (g : RibbonGraphHom C s t) := cast (sameHom s t).symm g
      (∀ s : R, lift s s (verticalTangle s).val.isotopyClass = other.id s) →
      (∀ (r s t : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)
        (L : ColoredRibbonSurface C r t), Nonempty (StackedRepresentative G H L) →
          lift r t L.isotopyClass = other.comp (lift r s G.isotopyClass) (lift s t H.isotopyClass)) →
      other = cat) ∧
    ∃ tensor : MonoidalCategory R, letI := tensor
    (𝟙_ R = ([] : List (SignedColor C))) ∧
    (∀ s t : R, s ⊗ t = (List.append s t : List (SignedColor C))) ∧
    (∀ s : R, HEq (tensor.leftUnitor s).hom (@CategoryStruct.id R cat.toCategoryStruct s) ∧ HEq (tensor.rightUnitor s).hom (@CategoryStruct.id R cat.toCategoryStruct s)) ∧
    (∀ r s t : R, HEq (tensor.associator r s t).hom (@CategoryStruct.id R cat.toCategoryStruct (List.append (List.append r s) t))) ∧
    (∀ (r s t u : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C t u),
      (∃ L : ColoredRibbonSurface C (List.append r t) (List.append s u), IsJuxtaposition G H L) ∧
      ∀ L : ColoredRibbonSurface C (List.append r t) (List.append s u), IsJuxtaposition G H L →
        HEq (arrow (List.append r t) (List.append s u) L.isotopyClass)
          (arrow r s G.isotopyClass ⊗ₘ arrow t u H.isotopyClass)) ∧
    (let T := RibbonTangleCat C
     ∃ tcat : Category.{max u v} T, letI := tcat
     ∃ tsame : ∀ s t : T, tcat.toQuiver.Hom s t = RibbonTangleHom C s t,
     ∃ ttensor : MonoidalCategory T, letI := ttensor
     ∃ incl : T ⥤ R, (∀ s : T, incl.obj s = (s : R)) ∧ incl.Faithful ∧
       (𝟙_ T = ([] : List (SignedColor C))) ∧
       (∀ s t : T, s ⊗ t = List.append s t) ∧
       (∃ mon : incl.Monoidal, letI := mon
         HEq (Functor.Monoidal.εIso incl).hom (𝟙 (𝟙_ R)) ∧
         ∀ s t : T, HEq (Functor.Monoidal.μIso incl s t).hom (@CategoryStruct.id R cat.toCategoryStruct (List.append s t))) ∧
       ∀ (s t : T) (g : RibbonTangleHom C s t),
         HEq (incl.map (cast (tsame s t).symm g)) (arrow s t g.toRibbonGraphHom)) ∧
    let normalized (F : R ⥤ C) : Prop :=
      (∀ s : R, F.obj s = boundaryObject s) ∧
      (∃ mon : F.Monoidal, letI := mon
        HEq (Functor.Monoidal.εIso F).hom (𝟙 (𝟙_ C)) ∧
        ∀ s t : R, HEq (Functor.Monoidal.μIso F s t).hom (boundaryAppendIso s t).inv) ∧
      ∀ (s t : R) (e : RibbonGenerator s t), e.IsDefining →
        HEq (F.map (arrow s t e.geometricRepresentative.isotopyClass)) (evalGenerator e)
    (∃! F : R ⥤ C, normalized F) ∧
    (∀ (s t : R) (e : SliceEvent s t) (g : RibbonGraphHom C s t),
      e.word.Realizes g ↔ g = e.geometricRepresentative.isotopyClass) ∧
    ∀ F : R ⥤ C, normalized F →
      ∀ (s t : R) (G : ColoredRibbonSurface C s t) (D : StandardProjection G) (d : SlicedProjection D),
        HEq (F.map (arrow s t G.isotopyClass)) d.evalDiagram :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
