/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Generators
public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Juxtaposition
public import Mathlib.CategoryTheory.Monoidal.Functor
import Turaev94.RibbonGraphs.OperatorProofs.Category
import Turaev94.RibbonGraphs.OperatorProofs.Monoidal
import Turaev94.RibbonGraphs.OperatorProofs.Presentation
import Turaev94.RibbonGraphs.OperatorProofs.Uniqueness
import Turaev94.RibbonGraphs.OperatorProofs.SliceRealization

/-!
# Conditional assembly of the geometric ribbon operator

The category structure and word presentation of I.2–3 descend evaluation to geometric
isotopy classes. The geometric elementary representatives identify the normalized maps.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti OperatorProofs

universe u v

/-- The operator of I.2.5 from the geometric category, its word presentation, and
realization of the generating words by their specified embedded representatives. -/
theorem exists_ribbonGraph_operator_of_inputs (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
    (category : let R := RibbonGraphCat C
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
         HEq (incl.map (cast (tsame s t).symm g)) (arrow s t g.toRibbonGraphHom)))
    (presentation : ∀ s t : List (SignedColor C),
    (∀ G : ColoredRibbonSurface C s t, ∃ (H : ColoredRibbonSurface C s t)
      (D : StandardProjection H) (d : SlicedProjection D), d.realization = G.isotopyClass) ∧
    (∀ w : RibbonWord s t, ∃! g : RibbonGraphHom C s t,
      ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H) (d : SlicedProjection D),
        d.realization = g ∧ WordEquiv true d.readWord w) ∧
    (∀ (u : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord t u)
      (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C t u) (g : RibbonGraphHom C s u),
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
        ((f.comp h).Realizes g ↔
          ∃ K : ColoredRibbonSurface C s u, Nonempty (StackedRepresentative G H K) ∧ K.isotopyClass = g)) ∧
    (∀ (u v : List (SignedColor C)) (f : RibbonWord s t) (h : RibbonWord u v)
      (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C u v) (g : RibbonGraphHom C (s ++ u) (t ++ v)),
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
        ((f.tensor h).Realizes g ↔
          ∃ K : ColoredRibbonSurface C (s ++ u) (t ++ v), IsJuxtaposition G H K ∧ K.isotopyClass = g)) ∧
    ∀ {G H : ColoredRibbonSurface C s t} {D : StandardProjection G} {E : StandardProjection H}
      (d : SlicedProjection D) (e : SlicedProjection E),
      d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord)
    (generators : ∀ (s t : List (SignedColor C)) (e : RibbonGenerator s t),
      (RibbonWord.ofGenerator e).Realizes e.geometricRepresentative.isotopyClass) :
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
        HEq (F.map (arrow s t G.isotopyClass)) d.evalDiagram := by
  let R := RibbonGraphCat C
  obtain ⟨cat, same, identity, stacking, tensor, unit, append, unitors, assoc, juxtapose, tangles⟩ := category
  let : Category.{max u v} R := cat
  let : MonoidalCategory R := tensor
  refine ⟨cat, same, identity, stacking, ?_, tensor, unit, append, unitors, assoc, juxtapose, tangles, ?_⟩
  · intro other sameHom lift hi hc
    exact category_eq_of_stacking other cat sameHom same hi identity
      (fun r s t G H => (stacking r s t G H).1) hc (fun r s t G H => (stacking r s t G H).2)
  let unique := fun s t => (presentation s t).2.1
  let P : PresentedArrows C := presentedArrows same unique
    (fun s t => (presentation s t).1) (fun s t => (presentation s t).2.2.2.2)
    identity (fun r s t f h => (presentation r s).2.2.1 t f h)
    (fun r s t G H => (stacking r s t G H).2)
  have tensor_map {r s a b : R} (f : RibbonWord r s) (h : RibbonWord a b) :
      HEq (P.arrow (f.tensor h)) (P.arrow f ⊗ₘ P.arrow h) :=
    wordArrow_tensor same unique f h ((presentation r s).2.2.2.1 a b f h)
      (fun G H => (juxtapose r s a b G H).2)
  have gen_map {s t : R} (e : RibbonGenerator s t) : P.arrow (.ofGenerator e) =
      cast (same s t).symm e.geometricRepresentative.isotopyClass :=
    wordArrow_of_realizes same unique (generators s t e)
  have onGenerators {s t : R} (e : RibbonGenerator s t) :
      HEq (P.operator.map (cast (same s t).symm e.geometricRepresentative.isotopyClass))
        (evalGenerator e) := by
    rw [← gen_map e]
    exact heq_of_eq (P.operator_map_arrow (.ofGenerator e))
  obtain ⟨mon, hε, hμ⟩ := P.exists_operator_monoidal append tensor_map unit unitors assoc
  let := mon
  intro normalized
  have determines (F : R ⥤ C) (hF : normalized F) : F = P.operator := by
    obtain ⟨objects, ⟨monF, _, hμF⟩, gens⟩ := hF
    let := monF
    apply P.functor_eq_of_defining append tensor_map F P.operator objects
      (fun s t => (hμF s t).trans (hμ s t).symm)
    intro s t e he
    exact ((congrArg F.map (gen_map e)) ▸ gens s t e he).trans
      (heq_of_eq (P.operator_map_arrow (.ofGenerator e))).symm
  refine ⟨⟨P.operator, ⟨fun _ => rfl, ⟨mon, hε, hμ⟩, fun _ _ e _ => onGenerators e⟩, determines⟩, ?_, ?_⟩
  · intro s t e g
    have h := realizes_sliceEvent generators e
    exact (realizes_iff_eq_wordClass unique e.word g).trans
      (by rw [← (realizes_iff_eq_wordClass unique _ _).mp h])
  · intro F hF s t G D d
    rw [determines F hF]
    have h : P.arrow d.readWord = cast (same s t).symm G.isotopyClass :=
      wordArrow_of_realizes same unique (realizes_readWord d)
    exact heq_of_eq ((congrArg P.operator.map h.symm).trans (P.operator_map_arrow d.readWord))

end Turaev94
