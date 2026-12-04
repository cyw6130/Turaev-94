/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.OrientedTriples
public import Turaev94.RibbonGraphs.Completeness.TripleSlices
public import Turaev94.RibbonGraphs.Completeness.TripleIsotopy
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness
import Mathlib.Tactic.FinCases

/-!
# The two words of Turaev I.(3.2.a) on smooth ribbon tangles

Each resolution of the projected triple point has three ordered slices.
Reading them gives the corresponding side of the braid relation. The shear
through the triple point gives equality of the realized geometric classes.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint

open CategoryTheory StandardProjection RibbonWord SignedColor

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private abbrev WordWithBoundary (C : Type*) [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] :=
  (s : List (SignedColor C)) × (t : List (SignedColor C)) × RibbonWord s t

private def flank (l r : List (SignedColor C)) (w : WordWithBoundary C) : WordWithBoundary C :=
  ⟨_,_,((RibbonWord.id l).tensor w.2.2).tensor (.id r)⟩

private def block (r : Bool) (a b c : SignedColor C) (k : Fin 3) : WordWithBoundary C :=
  let colors := ![a,b,c]
  flank (if onLeft r k then [colors k] else []) (if onLeft r k then [] else [colors k])
    ⟨_,_,crossing .pos (colors (front k)) (colors (rear k))⟩

private theorem slice_word (r : Bool) (a b c : SignedColor C) (k : Fin 3) :
    let S := slice r a b c k
    (⟨S.bottom,S.top,S.word⟩ : WordWithBoundary C) = block r a b c k := by
  let S := slice r a b c k
  change flank S.leftContext.colors S.rightContext.colors S.feature.read = _
  change flank (slice r a b c k).leftContext.colors (slice r a b c k).rightContext.colors
    (feature r a b c _ _ (front_lt_rear k)).read = _
  rw [slice_left_colors,slice_right_colors,feature_read]
  rfl

private theorem prepend {s t b : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
    {D : StandardProjection G} (S : HorizontalSlice D) (v : WordWithBoundary C)
    (hv : (⟨S.bottom,S.top,S.word⟩ : WordWithBoundary C) = v)
    (rest : Slices D v.2.1 b) :
    ∃ T : Slices D v.1 b, T.events = S.feature.event :: rest.events ∧
      T.readWord = v.2.2.comp rest.readWord := by
  subst v
  exact ⟨.step S rest,rfl,rfl⟩

private theorem event_list (r : Bool) (a b c : SignedColor C)
    (e : Event (tangle (bias r) a b c).val) :
    e.Occurs ↔ ∃ k : Fin 3, e = (slice r a b c k).feature.event := by
  rw [occurs_iff]
  constructor
  · rintro ⟨i,j,h,rfl⟩
    fin_cases i <;> fin_cases j
    all_goals first | contradiction | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨front k,rear k,front_lt_rear k,rfl⟩

private theorem make_slicing (r : Bool) (a b c : SignedColor C) (i j k : Fin 3)
    (all : ∀ u : Fin 3, u = i ∨ u = j ∨ u = k)
    (lo : cutHeight r i < cutHeight r j) (hi : cutHeight r j < cutHeight r k)
    (T : Slices (projection r a b c) [a,b,c] [c,b,a])
    (he : T.events = [(slice r a b c i).feature.event,(slice r a b c j).feature.event,
      (slice r a b c k).feature.event]) :
    ∃ d : (projection r a b c).SlicedProjection, d.readWord = T.readWord := by
  refine ⟨⟨isGeneric r a b c,T,?_,?_⟩,rfl⟩
  · intro e
    rw [he,event_list]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (h | h | h)
      · exact ⟨i,h⟩
      · exact ⟨j,h⟩
      · exact ⟨k,h⟩
    · rintro ⟨u,rfl⟩
      obtain rfl | rfl | rfl := all u <;> simp
  · rw [he]
    have elt (u v : Fin 3) (h : cutHeight r u < cutHeight r v) :
        (slice r a b c u).feature.event.upper (projection r a b c) <
          (slice r a b c v).feature.event.lower (projection r a b c) := by
      change (feature r a b c _ _ (front_lt_rear u)).event.upper (projection r a b c) <
        (feature r a b c _ _ (front_lt_rear v)).event.lower (projection r a b c)
      rw [feature_upper,feature_lower]
      exact h
    simpa using And.intro (And.intro (elt i j lo) (elt i k (lo.trans hi))) (elt j k hi)

/-- The right-first and left-first braid words are read from the two smooth resolutions. -/
theorem exists_slicing_orientedTriple (r mode : Bool) (a b c : SignedColor C) :
    ∃ d : (projection r a b c).SlicedProjection,
      WordEquiv mode d.readWord (orientedTriple r a b c) := by
  let mkStep (r : Bool) (k : Fin 3) {t} :=
    @prepend C _ _ _ _ _ t _ _ (slice r a b c k) _ (slice_word r a b c k)
  cases r
  case false =>
    obtain ⟨top,et,ht⟩ := mkStep false 0 (.vertical [c,b,a])
    obtain ⟨mid,em,hm⟩ := mkStep false 1 top
    obtain ⟨bot,eb,hb⟩ := mkStep false 2 mid
    obtain ⟨d,hd⟩ := make_slicing false a b c 2 1 0 (by intro u; fin_cases u <;> decide)
      (by norm_num [cutHeight,level,bias,front,rear]) (by norm_num [cutHeight,level,bias,front,rear])
      bot (by erw [eb,em,et]; rfl)
    refine ⟨d,?_⟩
    erw [hd,hb,hm,ht]
    apply WordEquiv.comp _ (WordEquiv.comp _ ((WordEquiv.compId _).trans _))
    · exact (WordEquiv.tensorUnitLeft _).tensor (.refl _)
    · exact WordEquiv.tensorUnitRight _
    · exact (WordEquiv.tensorUnitLeft _).tensor (.refl _)
  case true =>
    obtain ⟨top,et,ht⟩ := mkStep true 2 (.vertical [c,b,a])
    obtain ⟨mid,em,hm⟩ := mkStep true 1 top
    obtain ⟨bot,eb,hb⟩ := mkStep true 0 mid
    obtain ⟨d,hd⟩ := make_slicing true a b c 0 1 2 (by intro u; fin_cases u <;> decide)
      (by norm_num [cutHeight,level,bias,front,rear]) (by norm_num [cutHeight,level,bias,front,rear])
      bot (by erw [eb,em,et]; rfl)
    refine ⟨d,?_⟩
    erw [hd,hb,hm,ht]
    apply WordEquiv.comp _ (WordEquiv.comp _ ((WordEquiv.compId _).trans _))
    · exact WordEquiv.tensorUnitRight _
    · exact (WordEquiv.tensorUnitLeft _).tensor (.refl _)
    · exact WordEquiv.tensorUnitRight _

theorem exists_slicing_braidTriple (r mode : Bool) (U V W : C) :
    ∃ d : (projection r (down U) (down V) (down W)).SlicedProjection,
      WordEquiv mode d.readWord (braidTriple r U V W) := by
  cases r <;> exact exists_slicing_orientedTriple _ mode (down U) (down V) (down W)

/-- Any complete slicing of the oriented model gives the corresponding three-crossing word. -/
theorem wordEquiv_orientedTriple (r mode : Bool) (a b c : SignedColor C)
    {D : StandardProjection (tangle (bias r) a b c).val}
    (d : D.SlicedProjection) : WordEquiv mode d.readWord (orientedTriple r a b c) := by
  obtain ⟨e, he⟩ := exists_slicing_orientedTriple r mode a b c
  rw [d.readWord_eq e]
  exact he

/-- The two geometric resolutions of the triple point agree for arbitrary core directions. -/
theorem orientedTriple_realization_eq_and_wordEquiv (mode : Bool) (a b c : SignedColor C)
    {D : StandardProjection (tangle (bias true) a b c).val}
    {E : StandardProjection (tangle (bias false) a b c).val}
    (d : D.SlicedProjection) (e : E.SlicedProjection) :
    d.realization = e.realization ∧ WordEquiv mode d.readWord e.readWord :=
  ⟨isotopyClass_eq .., (wordEquiv_orientedTriple true mode a b c d).trans
    ((WordEquiv.orientedTriple mode a b c).trans (wordEquiv_orientedTriple false mode a b c e).symm)⟩

/-- Any slicing of the resolved triple point reads its side of the Yang–Baxter relation. -/
theorem wordEquiv_braidTriple (r mode : Bool) (U V W : C)
    {D : StandardProjection (tangle (bias r) (down U) (down V) (down W)).val}
    (d : D.SlicedProjection) : WordEquiv mode d.readWord (braidTriple r U V W) := by
  obtain ⟨e,he⟩ := exists_slicing_braidTriple r mode U V W
  rw [d.readWord_eq e]
  exact he

/-- The two full sliced lifts of I.(3.2.a) have equal geometric realizations and
equivalent read words in either of the two presentations. -/
theorem yangBaxter_realization_eq_and_wordEquiv (mode : Bool) (U V W : C)
    {D : StandardProjection (tangle (bias true) (down U) (down V) (down W)).val}
    {E : StandardProjection (tangle (bias false) (down U) (down V) (down W)).val}
    (d : D.SlicedProjection) (e : E.SlicedProjection) :
    d.realization = e.realization ∧ WordEquiv mode d.readWord e.readWord :=
  ⟨isotopyClass_eq .., (wordEquiv_braidTriple true mode U V W d).trans
    ((WordEquiv.tangle (.yangBaxter U V W)).trans (wordEquiv_braidTriple false mode U V W e).symm)⟩

end

end Turaev94.RibbonGraphs.TriplePoint
