/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlSlicing
public import Turaev94.RibbonGraphs.Soundness.MixedCrossing
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Raw reading and geometric arrow of a blackboard curl

Read the three actual singular fibers before applying a tangle relation. In
the geometric category their word evaluates to the expanded downward curl.
The ambient isotopy identifies the surface itself with the signed helicoid.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl.Drawing

open CategoryTheory MonoidalCategory StandardProjection RibbonWord SignedColor
open scoped Classical

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {s : CrossingSign} (D : Drawing s) (V : C)

/-- The three actual fibers read the padded diagram on the nose. -/
theorem exists_slicing_readWord :
    ∃ d : SlicedProjection (D.projection V), d.readWord = (SlicedDiagram.downwardCurl s V).word := by
  let E (k : FeatureKind) := (D.feature V k).event
  obtain ⟨t,ht,wt⟩ := Slices.exists_step_read (D.slice V .maximum) [] [down V] (RibbonWord.cap V)
    (D.slice_colors V .maximum).1 (D.slice_colors V .maximum).2 (D.read_maximum V) (.vertical _)
  obtain ⟨m,hm,wm⟩ := Slices.exists_step_read (D.slice V .crossing) [up V] [] (RibbonWord.xCross s V V)
    (D.slice_colors V .crossing).1 (D.slice_colors V .crossing).2 (D.read_crossing V) t
  obtain ⟨b,hb,wb⟩ := Slices.exists_step_read (D.slice V .minimum) [] [down V] (RibbonWord.cupNeg V)
    (D.slice_colors V .minimum).1 (D.slice_colors V .minimum).2 (D.read_minimum V) m
  have he : b.events = [E .minimum,E .crossing,E .maximum] := by rw [hb,hm,ht]; rfl
  let d : SlicedProjection (D.projection V) := {
    generic := D.generic V
    slices := b
    complete := by
      intro e
      rw [he,D.occurs_iff V]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (rfl|rfl|rfl)
        exacts [⟨.minimum,rfl⟩,⟨.crossing,rfl⟩,⟨.maximum,rfl⟩]
      · rintro ⟨k,rfl⟩
        cases k <;> simp [E]
    ordered := by
      rw [he]
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,List.Pairwise.nil,IsEmpty.forall_iff,and_true,
        forall_eq_or_imp,forall_eq,E]
      obtain ⟨h,h'⟩ := D.ordered_levels
      simp only [(D.event_location V _).1,(D.event_location V _).2.1]
      exact ⟨⟨h,h.trans h'⟩,h',by simp⟩ }
  refine ⟨d,?_⟩
  change b.readWord = _
  rw [wb, wm, wt]
  rfl

/-- Unit laws remove every identity padding in the three-fiber reading. -/
theorem evalInGeom_readWord (M : RibbonGraphCategoryData C)
    {P : StandardProjection (D.tangle V).val} (d : SlicedProjection P) :
    M.evalInGeom d.readWord = M.evalInGeom (downwardCurl s V) := by
  obtain ⟨e, he⟩ := D.exists_slicing_readWord V
  rw [d.readWord_eq e, he]
  let := M.category
  let := M.monoidal
  have left {a b} (w : RibbonWord a b) :=
    @evalInGeom_tensor_unit_left (RibbonGraphCat C) M.category M.monoidal C _ _ _ (fun x ↦ x) M.same M.append (s := a) (t := b) M.unit
      (fun x ↦ (M.unitors x).1) w
  have right {a b} (w : RibbonWord a b) :=
    @evalInGeom_tensor_unit_right (RibbonGraphCat C) M.category M.monoidal C _ _ _ (fun x ↦ x) M.same M.append (s := a) (t := b) M.unit
      (fun x ↦ (M.unitors x).2) w
  have seq {a b c} {f f' : RibbonWord a b} {g g' : RibbonWord b c}
      (h : M.evalInGeom f = M.evalInGeom f') (k : M.evalInGeom g = M.evalInGeom g') :
      M.evalInGeom (f.comp g) = M.evalInGeom (f'.comp g') := congrArg₂ _ h k
  have par {a b c d} {f f' : RibbonWord a b} {g g' : RibbonWord c d}
      (h : M.evalInGeom f = M.evalInGeom f') (k : M.evalInGeom g = M.evalInGeom g') :
      M.evalInGeom (f.tensor g) = M.evalInGeom (f'.tensor g') := by
    exact congrArg₂ (fun x y ↦ @Quiver.Hom.cast (RibbonGraphCat C) M.category.toQuiver _ _ _ _ (M.append a c) (M.append b d) (x ⊗ₘ y)) h k
  exact seq (par (left _) rfl) (seq (right _) ((@Category.comp_id (RibbonGraphCat C)
    M.category _ _ _).trans (par (left _) rfl)))

/-- The actual surface of the drawing is a model of the signed twist. -/
theorem geometricModel_twist : GeometricModel (twist s V) (D.tangle V).val := by
  have h := ambientIsotopic_coloredTangle (turns s) D.radius (.down V) D.blackboard
  cases s <;> exact .isotopy (.generator _) h

/-- For this drawing, reconstruction is equivalent to evaluation of its expanded curl. -/
theorem evalInGeom_readWord_eq_realization_iff (M : RibbonGraphCategoryData C)
    {P : StandardProjection (D.tangle V).val} (d : SlicedProjection P) :
    M.evalInGeom d.readWord = cast (M.same _ _).symm d.realization ↔
      M.evalInGeom (downwardCurl s V) = M.evalInGeom (twist s V) := by
  have h : M.evalInGeom (twist s V) = cast (M.same _ _).symm d.realization :=
    (D.geometricModel_twist V).evalInGeom_eq M
  rw [D.evalInGeom_readWord V M d, h]

end Turaev94.RibbonGraphs.Curl.Drawing
