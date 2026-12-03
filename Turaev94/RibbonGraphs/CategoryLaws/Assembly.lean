/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.StackQuotient
public import Turaev94.RibbonGraphs.CategoryLaws.TangleInclusion
import Turaev94.RibbonGraphs.CategoryLaws.TensorAssociativity
import Turaev94.RibbonGraphs.CategoryLaws.TensorUnit
import Turaev94.RibbonGraphs.CategoryLaws.VerticalDescent
import Turaev94.RibbonGraphs.CategoryLaws.VerticalAssociativity
import Turaev94.RibbonGraphs.CategoryLaws.VerticalTensor
import Turaev94.RibbonGraphs.CategoryLaws.WordMonoidal

/-!
# Categorical assembly from the decorated vertical laws

The quotient uses the geometric representatives as identities, composition
and tensor. The word equalities give the strict comparison isomorphisms,
and the zero-coupon fiber gives the faithful strict monoidal inclusion.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory RibbonGraphs

universe u v

/-- Existence of decorated stacks gives the strict monoidal graph category and its faithful tangle inclusion. -/
theorem exists_ribbonGraph_category_of_stack (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C]
    (hstack : ∀ {r s t : List (SignedColor C)} (G : ColoredRibbonSurface C r s)
      (H : ColoredRibbonSurface C s t), ∃ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L)) :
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
         HEq (incl.map (cast (tsame s t).symm g)) (arrow s t g.toRibbonGraphHom)) := by
  obtain ⟨comp,realizes⟩ := exists_stack_operation (C := C) (@hstack)
    (fun hg hh P Q ↦ P.ambientIsotopic_of_ambientIsotopic Q hg hh)
  let W := List (SignedColor C)
  let cat : Category.{max u v} W := {
    Hom := RibbonGraphHom C
    id := fun s ↦ (verticalTangle s).val.isotopyClass
    comp := @comp
    id_comp := fun f ↦ stack_operation_id_comp (@hstack) (@comp) (@realizes) f
    comp_id := fun f ↦ stack_operation_comp_id (@hstack) (@comp) (@realizes) f
    assoc := fun f g h ↦ stack_operation_assoc (@hstack) (@comp) (@realizes) (@ambientIsotopic_stack_assoc C _ _ _) f g h }
  let tensor : MonoidalCategory W := @monoidalCategoryOfAppend (SignedColor C) cat
    (fun {_ _ _ _} f g ↦ RibbonGraphHom.juxtapose f g)
    (fun r s ↦ (isJuxtaposition_verticalTangle r s).isotopyClass_eq_juxtapose.symm)
    (fun {_ _ _ _ _ _} f g i j ↦ stack_operation_interchange (@hstack) (@comp) (@realizes) f g i j)
    (fun {_ _ _ _ _ _} f g h ↦ RibbonGraphHom.juxtapose_assoc f g h)
    (fun {r s} f ↦ by
      change HEq ((verticalTangle ([] : W)).val.isotopyClass.juxtapose f) f
      induction f using Quotient.inductionOn with | _ G
      exact ((verticalTangle ([] : W)).val.isJuxtaposition_juxtapose G).empty_left)
    (fun {r s} f ↦ by
      change HEq (RibbonGraphHom.juxtapose f (verticalTangle ([] : W)).val.isotopyClass) f
      induction f using Quotient.inductionOn with | _ G
      exact (G.isJuxtaposition_juxtapose (verticalTangle ([] : W)).val).empty_right)
  dsimp only
  refine ⟨cat,fun _ _ ↦ rfl,fun _ ↦ rfl,?_,tensor,rfl,(fun _ _ ↦ rfl),?_,?_,?_,?_⟩
  · exact fun _ _ _ G H ↦ ⟨hstack G H,fun _ h ↦ (realizes h.some).symm⟩
  · intro s
    exact ⟨@eqToHom_heq_id_cod W cat _ _ (List.nil_append s),@eqToHom_heq_id_cod W cat _ _ (List.append_nil s)⟩
  · intro r s t
    exact @eqToHom_heq_id_dom W cat _ _ (List.append_assoc r s t)
  · exact fun _ _ _ _ G H ↦ ⟨exists_juxtaposition G H,fun _ h ↦ heq_of_eq h.isotopyClass_eq_juxtapose⟩
  · exact @exists_tangle_inclusion C _ _ _ cat tensor (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ _ G H ↦ ⟨hstack G H,fun _ h ↦ (realizes h.some).symm⟩)
      (fun _ _ _ _ _ _ _ h ↦ heq_of_eq h.isotopyClass_eq_juxtapose)

end Turaev94
