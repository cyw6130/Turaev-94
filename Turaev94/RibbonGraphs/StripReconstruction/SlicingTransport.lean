/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.RealizationProofs.SlicedReading
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices

/-!
# Transporting the literal word across a change of diagram

When heights agree, the core correspondence need only preserve horizontal
positions at event levels. The ordinary fibers there recover both side
contexts, including their signed colors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
  {D : StandardProjection G} {E : StandardProjection H}

/-- The ordered lower and upper heights of the actual events in a slicing. -/
noncomputable def SlicedProjection.eventExtents (d : D.SlicedProjection) : List (ℝ × ℝ) :=
  d.slices.events.map fun e ↦ (e.lower D,e.upper D)

/-- A relabeling preserving occurrence and both event heights preserves the ordered
list of extents, including the two distinct base heights of each coupon. -/
theorem SlicedProjection.eventExtents_eq_of_event_equiv (d : D.SlicedProjection)
    (v : E.SlicedProjection) (n : Event G ≃ Event H)
    (occurs : ∀ e, (n e).Occurs ↔ e.Occurs)
    (levels : ∀ e, (n e).lower E = e.lower D ∧ (n e).upper E = e.upper D) :
    v.eventExtents = d.eventExtents := by
  let r (a b : Event H) := a.lower E < b.lower E
  have : Std.Antisymm r := ⟨fun _ _ h k ↦ (lt_asymm h k).elim⟩
  have : Std.Irrefl r := ⟨fun e ↦ lt_irrefl (e.lower E)⟩
  have ordered : (d.slices.events.map n).Pairwise r := List.pairwise_map.mpr <|
    d.ordered.imp (fun {a b} h ↦ (levels a).1.trans_lt
      (((a.lower_le_upper D).trans_lt h).trans_eq (levels b).1.symm))
  have eq : v.slices.events = d.slices.events.map n := List.Pairwise.eq_of_mem_iff
    (v.ordered.imp (fun {a _} h ↦ (a.lower_le_upper E).trans_lt h)) ordered (by
      intro e
      obtain ⟨e,rfl⟩ := n.surjective e
      rw [List.mem_map_of_injective n.injective,v.complete,d.complete,occurs])
  simp only [eventExtents,eq,List.map_map]
  exact List.map_congr_left fun e _ ↦ Prod.ext (levels e).1 (levels e).2

/-- Transport a complete slicing along a correspondence of events, local features,
and ordinary core points at their central levels. -/
theorem SlicedProjection.exists_slicing_of_event_equiv (d : D.SlicedProjection) (gen : E.IsGeneric)
    (m : G.surface.CorePoint ≃ H.surface.CorePoint) (n : Event G ≃ Event H)
    (features : LocalFeature G → LocalFeature H)
    (occurs : ∀ e, (n e).Occurs ↔ e.Occurs)
    (levels : ∀ e, (n e).lower E = e.lower D ∧ (n e).upper E = e.upper D)
    (sides : ∀ e, e.Occurs → (n e).left E = e.left D ∧ (n e).right E = e.right D)
    (read : ∀ f, (features f).event = n f.event ∧ (features f).read = f.read)
    (height : ∀ p, (H.surface.location (m p)).2 = (G.surface.location p).2)
    (location : ∀ e : Event G, e.Occurs → ∀ p, (G.surface.location p).2 ∈ Icc (e.lower D) (e.upper D) →
      H.surface.location (m p) = G.surface.location p)
    (vel : ∀ p, (H.surface.tangent (m p)).2 = (G.surface.tangent p).2)
    (color : ∀ p a b, regularColor H (m p) a = regularColor G p b) :
    ∃ v : E.SlicedProjection, v.slices.events = d.slices.events.map n ∧ v.readWord = d.readWord := by
  have cut (e : Event G) (he : e.Occurs) {z : ℝ} (hz : z ∈ Icc (e.lower D) (e.upper D))
      {A : Set ℝ} (L : CutContext G z A) : ∃ T : CutContext H z A, T.colors = L.colors := by
    have loc (p : G.surface.CorePoint) (h : (G.surface.location p).2 = z) :=
      location e he p (h ▸ hz)
    let T : CutContext H z A := {
      points := L.points.map m
      complete p := by
        obtain ⟨p,rfl⟩ := m.surjective p
        rw [List.mem_map_of_injective m.injective,L.complete,height]
        exact and_congr_right fun h ↦ by rw [loc p h]
      ordered := List.pairwise_map.mpr (L.ordered.imp_of_mem (by
        intro p q hp hq lt
        rwa [loc p (((L.complete p).mp hp).1),loc q (((L.complete q).mp hq).1)]))
      regular p hp := by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        rw [vel]
        exact L.regular q hq }
    refine ⟨T,?_⟩
    simp only [CutContext.colors,T,List.attach_map,List.map_map]
    exact List.map_congr_left fun p _ ↦ color p.val
      (by rw [vel]; exact L.regular _ p.property) (L.regular _ p.property)
  have slices {a b : List (SignedColor C)} (S : Slices D a b) :
      ∃ T : Slices E a b, T.events = S.events.map n ∧ T.readWord = S.readWord := by
    induction S with
    | vertical => exact ⟨.vertical _,rfl,rfl⟩
    | step S _ ih =>
      obtain ⟨tail,et,wt⟩ := ih
      let f := S.feature
      have ⟨ev,word⟩ := read f
      have ⟨lo,hi⟩ := levels f.event
      have ⟨left,right⟩ := sides f.event f.occurs
      have le := f.event.lower_le_upper D
      have mid : (f.event.lower D + f.event.upper D)/2 ∈ Icc (f.event.lower D) (f.event.upper D) := by
        constructor <;> linarith only [le]
      have liftCut {z v : ℝ} {A B : Set ℝ} (hz : z ∈ Icc (f.event.lower D) (f.event.upper D))
          (L : CutContext G z A) (eq : z = v) (same : A = B) :
          ∃ T : CutContext H v B, T.colors = L.colors := by
        subst v B
        exact cut f.event f.occurs hz L
      have center : (f.event.lower D + f.event.upper D)/2 =
          ((features f).event.lower E + (features f).event.upper E)/2 := by rw [ev,lo,hi]
      obtain ⟨L,hl⟩ := liftCut mid S.leftContext center
        (show _ = Iio ((features f).event.left E) by rw [ev,left])
      obtain ⟨R,hr⟩ := liftCut mid S.rightContext center
        (show _ = Ioi ((features f).event.right E) by rw [ev,right])
      let U : HorizontalSlice E := ⟨features f,L,R⟩
      obtain ⟨T,events,w⟩ := Slices.exists_step_read U _ _ f.read.2.2 hl hr word tail
      exact ⟨T,events.trans (congrArg₂ List.cons ev et),w.trans (congrArg S.word.comp wt)⟩
  obtain ⟨T,events,word⟩ := slices d.slices
  refine ⟨⟨gen,T,?_,?_⟩,events,word⟩
  · intro f
    obtain ⟨e,rfl⟩ := n.surjective f
    rw [events,List.mem_map_of_injective n.injective,d.complete,occurs]
  · rw [events,List.pairwise_map]
    exact d.ordered.imp fun {e f} h ↦ (levels e).2.trans_lt (h.trans_eq (levels f).1.symm)

end Turaev94.RibbonGraphs.StandardProjection
