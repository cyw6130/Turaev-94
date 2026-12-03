/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlEvents
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedReading
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedWords
public import Turaev94.RibbonGraphs.RealizationProofs.Tangle
public import Turaev94.RibbonGraphs.Generators

/-!
# Reading a blackboard curl as the twist generator

The two extrema each have a downward strand on their right. The crossing has
an upward strand on its left. These cuts produce the curl word and hence, by
the fundamental relations, the single signed twist on the helicoid's isotopy class.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl.Drawing

open Set CategoryTheory StandardProjection SignedColor
open scoped Classical

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s : CrossingSign} (D : Drawing s) (V : C)

def context (k : FeatureKind) (A : Set ℝ) (ha : D.eventX k ∉ A) :
    CutContext (D.tangle V).val (D.eventZ k) A := by
  classical
  let q := D.ordinary V k
  let G := (D.tangle V).val.surface
  refine { points := if (G.location q).1 ∈ A then [q] else [], complete := ?_, ordered := ?_, regular := ?_ }
  · intro p
    by_cases h : (G.location q).1 ∈ A
    · simp only [ite_eq_left h,List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨D.ordinary_height V k,h⟩
      · rintro ⟨hz,hx⟩
        exact (D.singular_fiber V k p hz).resolve_right (fun e ↦ ha (e ▸ hx))
    · simp only [ite_eq_right h,List.not_mem_nil,false_iff,not_and]
      intro hz hx
      obtain rfl|e := D.singular_fiber V k p hz
      · exact h hx
      · exact ha (e ▸ hx)
  · split <;> simp
  · intro p hp
    split at hp
    · obtain rfl := List.mem_singleton.mp hp
      exact D.ordinary_regular V k
    · exact (List.not_mem_nil hp).elim

private theorem colors_singleton {G : ColoredRibbonSurface C (s := [down V]) (t := [down V])}
    {z : ℝ} {A : Set ℝ} (S : CutContext G z A) (p : G.surface.CorePoint) (hp : S.points = [p])
    (h : (G.surface.tangent p).2 ≠ 0) : S.colors = [regularColor G p h] := by
  obtain ⟨l,hc,ho,hr⟩ := S
  dsimp only at hp
  subst l
  simp [CutContext.colors,List.attach_cons]


theorem context_colors (k : FeatureKind) (A : Set ℝ) (ha) :
    (D.context V k A ha).colors =
      if ((D.tangle V).val.surface.location (D.ordinary V k)).1 ∈ A then
        [regularColor (D.tangle V).val (D.ordinary V k) (D.ordinary_regular V k)] else [] := by
  classical
  split
  · apply colors_singleton
    simp only [context,ite_eq_left (by assumption)]
  · simp [CutContext.colors,context,show ((D.tangle V).val.surface.location (D.ordinary V k)).1 ∉ A by assumption]

def contextAt (k : FeatureKind) (side : ℝ → Set ℝ) (h : ∀ x, x ∉ side x)
    {z x : ℝ} (hz : z = D.eventZ k) (hx : x = D.eventX k) : CutContext (D.tangle V).val z (side x) := by
  subst z x
  exact D.context V k _ (h _)

private theorem contextAt_colors (k : FeatureKind) (side : ℝ → Set ℝ) (h : ∀ x, x ∉ side x)
    {z x : ℝ} (hz : z = D.eventZ k) (hx : x = D.eventX k) :
    (D.contextAt V k side h hz hx).colors =
      if ((D.tangle V).val.surface.location (D.ordinary V k)).1 ∈ side (D.eventX k) then
        [regularColor (D.tangle V).val (D.ordinary V k) (D.ordinary_regular V k)] else [] := by
  subst z x
  exact D.context_colors V k _ (h _)

/-- The actual event and the two open half-fibers at its singular level. -/
def slice (k : FeatureKind) : HorizontalSlice (D.projection V) :=
  let h := D.event_location V k
  let hz : ((D.feature V k).event.lower (D.projection V) + (D.feature V k).event.upper (D.projection V))/2
      = D.eventZ k := by rw [h.1,h.2.1]; ring
  ⟨D.feature V k,D.contextAt V k Iio lt_irrefl hz h.2.2.1,D.contextAt V k Ioi lt_irrefl hz h.2.2.2⟩

theorem slice_colors (k : FeatureKind) :
    (D.slice V k).leftContext.colors = (if k = .crossing then [up V] else []) ∧
    (D.slice V k).rightContext.colors = (if k = .crossing then [] else [down V]) := by
  dsimp only [slice]
  erw [contextAt_colors,contextAt_colors]
  simp only [mem_Iio,mem_Ioi]
  cases k
  · have h : D.eventX .minimum < ((D.tangle V).val.surface.location (D.ordinary V .minimum)).1 := by
      rw [ordinary,location]; exact D.levels.peak_left_ordinary
    simp [h,h.not_gt,D.color_of_positive V _ (D.ordinary_bottom_velocity V)]
  · have h : ((D.tangle V).val.surface.location (D.ordinary V .crossing)).1 < D.eventX .crossing := by
      rw [ordinary,location]; exact D.levels.half_left_cross
    simp [h,h.not_gt,D.color_of_negative V _ (D.ordinary_middle_velocity V)]
  · have h : D.eventX .maximum < ((D.tangle V).val.surface.location (D.ordinary V .maximum)).1 := by
      rw [ordinary,location,coreX_reflect]; exact D.levels.peak_left_ordinary
    simp [h,h.not_gt,D.color_of_positive V _ (D.ordinary_top_velocity V)]

/-- All three geometric slices, with complete event coverage and the signed twist reading. -/
theorem exists_slicing :
    ∃ d : SlicedProjection (D.projection V), WordEquiv false d.readWord (RibbonWord.twist s V) := by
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
  change WordEquiv false b.readWord _
  rw [wb,wm,wt]
  exact SlicedDiagram.downwardCurl_word s V

end

end Turaev94.RibbonGraphs.Curl.Drawing

namespace Turaev94.RibbonGraphs.Curl

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

theorem realizesTangle_twist (s : CrossingSign) (V : C) :
    (RibbonWord.twist s V).RealizesTangle (Quotient.mk _ (Twist.coloredTangle (turns s) (.down V))) := by
  obtain ⟨D⟩ := nonempty_drawing s
  obtain ⟨d,h⟩ := D.exists_slicing V
  exact ⟨D.tangle V,D.projection V,d,(Quotient.sound (ambientIsotopic_coloredTangle
    (turns s) D.radius (.down V) D.blackboard)).symm,h⟩

theorem realizes_twist (s : CrossingSign) (V : C) :
    (RibbonWord.twist s V).Realizes (RibbonGenerator.twist s V).geometricRepresentative.isotopyClass := by
  have h := ((RibbonWord.twist s V).realizesTangle_iff _).mp (realizesTangle_twist s V)
  cases s <;> exact h

end Turaev94.RibbonGraphs.Curl
