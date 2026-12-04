/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.SnakeSlicing
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedWords
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# The snake words on a ribbon isotopic to the identity

Read the two events with their actual contexts and remove the empty
horizontal and vertical padding by the category and tensor-unit laws.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Snake

open CategoryTheory MonoidalCategory StandardProjection SignedColor RibbonWord

noncomputable section

variable {R : ℝ} (L : Curl.Levels R)
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

def diagram : (a : SignedColor C) → SlicedDiagram [a] [a]
  | down V => .step [] [down V] (.generator (.cup V)) <|
      .step [down V] [] (.generator (.cap V)) (.vertical _)
  | up V => .step [up V] [] (.generator (.cup V)) <|
      .step [] [up V] (.generator (.cap V)) (.vertical _)

/-- The composites on the left of the two snake relations. -/
def word : (a : SignedColor C) → RibbonWord [a] [a]
  | down V => ((cup V).tensor (.id [down V])).comp ((RibbonWord.id [down V]).tensor (cap V))
  | up V => ((RibbonWord.id [up V]).tensor (cup V)).comp ((cap V).tensor (.id [up V]))

private theorem complete_slicing {a : SignedColor C} (s : Slices (projection R a) [a] [a])
    (h : s.events = [(feature L a .bottom).event,(feature L a .top).event]) :
    ∃ d : SlicedProjection (projection R a), d.readWord = s.readWord := by
  refine ⟨{generic := generic L a, slices := s, complete := ?_, ordered := ?_},rfl⟩
  · intro e
    rw [h,occurs_iff L a]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      exacts [⟨.bottom,rfl⟩,⟨.top,rfl⟩]
    · rintro ⟨b,rfl⟩
      cases b <;> simp
  · rw [h]
    simp only [List.pairwise_cons,List.mem_singleton,forall_eq, List.not_mem_nil,IsEmpty.forall_iff,List.Pairwise.nil,and_true]
    rw [(event_heights L a .bottom).2,(event_heights L a .top).1]
    exact ⟨ordered L,fun _ ↦ trivial⟩

include L in
theorem exists_slicing_readWord (a : SignedColor C) :
    ∃ d : SlicedProjection (projection R a), d.readWord = (diagram a).word := by
  cases a with
  | down V =>
    obtain ⟨t,ht,wt⟩ := Slices.exists_step_read (slice L (down V) .top) [down V] [] (cap V)
      (slice_colors L _ _).1 (slice_colors L _ _).2 (read_maximum L _) (.vertical _)
    obtain ⟨b,hb,wb⟩ := Slices.exists_step_read (slice L (down V) .bottom) [] [down V] (cup V)
      (slice_colors L _ _).1 (slice_colors L _ _).2 (read_minimum L _) t
    obtain ⟨d,hd⟩ := complete_slicing L b (by rw [hb,ht]; rfl)
    exact ⟨d,by rw [hd,wb,wt]; rfl⟩
  | up V =>
    obtain ⟨t,ht,wt⟩ := Slices.exists_step_read (slice L (up V) .top) [] [up V] (cap V)
      (slice_colors L _ _).1 (slice_colors L _ _).2 (read_maximum L _) (.vertical _)
    obtain ⟨b,hb,wb⟩ := Slices.exists_step_read (slice L (up V) .bottom) [up V] [] (cup V)
      (slice_colors L _ _).1 (slice_colors L _ _).2 (read_minimum L _) t
    obtain ⟨d,hd⟩ := complete_slicing L b (by rw [hb,ht]; rfl)
    exact ⟨d,by rw [hd,wb,wt]; rfl⟩

include L in
theorem evalInGeom_readWord (M : RibbonGraphCategoryData C) (a : SignedColor C)
    {P : StandardProjection (tangle R a).val} (d : SlicedProjection P) :
    M.evalInGeom d.readWord = M.evalInGeom (word a) := by
  obtain ⟨e,he⟩ := exists_slicing_readWord L a
  rw [d.readWord_eq e,he]
  let := M.category
  let := M.monoidal
  have left {a b} (w : RibbonWord a b) :=
    @evalInGeom_tensor_unit_left (RibbonGraphCat C) M.category M.monoidal C _ _ _
      (fun x ↦ x) M.same M.append a b M.unit (fun x ↦ (M.unitors x).1) w
  have right {a b} (w : RibbonWord a b) :=
    @evalInGeom_tensor_unit_right (RibbonGraphCat C) M.category M.monoidal C _ _ _
      (fun x ↦ x) M.same M.append a b M.unit (fun x ↦ (M.unitors x).2) w
  have par {b c f g} {w w' : RibbonWord b c} {u u' : RibbonWord f g}
      (h : M.evalInGeom w = M.evalInGeom w') (k : M.evalInGeom u = M.evalInGeom u') :
      M.evalInGeom (w.tensor u) = M.evalInGeom (w'.tensor u') := by
    exact congrArg₂ (fun x y ↦ @Quiver.Hom.cast (RibbonGraphCat C) M.category.toQuiver _ _ _ _
      (M.append b f) (M.append c g) (x ⊗ₘ y)) h k
  cases a with
  | down V =>
    exact congrArg₂ (@CategoryStruct.comp (RibbonGraphCat C) M.category.toCategoryStruct _ _ _)
      (par (left _) rfl) ((@Category.comp_id (RibbonGraphCat C) M.category _ _ _).trans (right _))
  | up V =>
    exact congrArg₂ (@CategoryStruct.comp (RibbonGraphCat C) M.category.toCategoryStruct _ _ _)
      (right _) ((@Category.comp_id (RibbonGraphCat C) M.category _ _ _).trans (par (left _) rfl))

theorem realization_eq_id (M : RibbonGraphCategoryData C) (a : SignedColor C)
    {P : StandardProjection (tangle R a).val} (d : SlicedProjection P) :
    cast (M.same _ _).symm d.realization = M.evalInGeom (.id [a]) := by
  exact (congrArg (cast (M.same _ _).symm) (ambientIsotopic_vertical R a).isotopyClass_eq).trans (M.vertical _)

include L in
/-- Reconstruction on this explicit two-event drawing is equivalent to the
corresponding evaluated snake relation. -/
theorem evalInGeom_word_eq_id_iff (M : RibbonGraphCategoryData C) (a : SignedColor C)
    {P : StandardProjection (tangle R a).val} (d : SlicedProjection P) :
    M.evalInGeom (word a) = M.evalInGeom (.id [a]) ↔
      M.evalInGeom d.readWord = cast (M.same _ _).symm d.realization := by
  rw [evalInGeom_readWord L M a d,realization_eq_id M a d]

end

end Turaev94.RibbonGraphs.Snake
