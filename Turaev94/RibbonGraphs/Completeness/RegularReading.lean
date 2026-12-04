/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CutNeighborhoods
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices
import Mathlib.Data.List.Sort

/-!
# Reading across a regular interval of a sampled movie

For each occurring event, compare the local generator and the number of
ordinary branches in its left cut. A height-order-preserving continuation
of the events places these data in the same order in both complete slicings.
No ordering of the continuation is required for events that do not occur.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
variable {D : StandardProjection G} {E : StandardProjection H}

private noncomputable def Slices.occurring {a b} : Slices D a b → List {e : Event G // e.Occurs}
  | .vertical _ => []
  | .step S rest => ⟨S.feature.event,S.feature.occurs⟩ :: rest.occurring

private theorem Slices.map_occurring {a b} (S : Slices D a b) :
    S.occurring.map Subtype.val = S.events := by
  induction S with
  | vertical => rfl
  | step _ _ ih => exact congrArg₂ List.cons rfl ih

private theorem SlicedProjection.mem_occurring (d : D.SlicedProjection) (e : {e : Event G // e.Occurs}) :
    e ∈ d.slices.occurring := by
  have h := (d.complete e.val).mpr e.property
  rwa [← d.slices.map_occurring,List.mem_map_of_injective Subtype.val_injective] at h

private theorem SlicedProjection.ordered_occurring (d : D.SlicedProjection) :
    d.slices.occurring.Pairwise (fun p q ↦ p.val.lower D < q.val.lower D) := by
  have h := d.ordered.imp (fun {p q} h ↦ (p.lower_le_upper D).trans_lt h)
  rwa [← d.slices.map_occurring,List.pairwise_map] at h

private theorem Slices.rankedFeatures_of_continuation
    (m : {e : Event G // e.Occurs} → {f : Event H // f.Occurs})
    (features : ∀ (A : HorizontalSlice D) (B : HorizontalSlice E),
      (m ⟨A.feature.event,A.feature.occurs⟩).val = B.feature.event →
      A.rank = B.rank ∧ A.feature.read = B.feature.read)
    {a b} (S : Slices D a b) : ∀ {c v} (T : Slices E c v),
      S.occurring.map m = T.occurring → S.rankedFeatures = T.rankedFeatures := by
  induction S with
  | vertical =>
    intro _ _ T h
    cases T with
    | vertical => rfl
    | step => cases h
  | step A rest ih =>
    intro _ _ T h
    cases T with
    | vertical => cases h
    | step B tail =>
      obtain ⟨head,below⟩ := List.cons.inj h
      obtain ⟨rank,letter⟩ := features A B (congrArg Subtype.val head)
      exact congrArg₂ List.cons (Prod.ext rank letter) (ih tail below)

/-- An order-preserving bijection of the occurring events suffices for a
regular step once their local features agree and their left cut fibers have
equal cardinalities. These cardinalities are computed directly on the cores. -/
theorem SlicedProjection.readWord_eq_of_event_continuation (d : D.SlicedProjection) (e : E.SlicedProjection)
    (m : {a : Event G // a.Occurs} ≃ {b : Event H // b.Occurs})
    (order : ∀ a b, a.val.lower D < b.val.lower D → (m a).val.lower E < (m b).val.lower E)
    (features : ∀ (A : HorizontalSlice D) (B : HorizontalSlice E),
      (m ⟨A.feature.event,A.feature.occurs⟩).val = B.feature.event →
      A.feature.read = B.feature.read ∧
      (∑ i : G.surface.Strand, {u ∈ G.surface.coreDomain i |
        (G.surface.projectedCore i u).2 = (A.feature.event.lower D + A.feature.event.upper D)/2 ∧
        (G.surface.projectedCore i u).1 < A.feature.event.left D}.ncard) =
      ∑ i : H.surface.Strand, {u ∈ H.surface.coreDomain i |
        (H.surface.projectedCore i u).2 = (B.feature.event.lower E + B.feature.event.upper E)/2 ∧
        (H.surface.projectedCore i u).1 < B.feature.event.left E}.ncard) :
    d.readWord = e.readWord := by
  let lt (p q : {e : Event H // e.Occurs}) := p.val.lower E < q.val.lower E
  have : Std.Antisymm lt := ⟨fun _ _ h k ↦ (lt_asymm h k).elim⟩
  have : Std.Irrefl lt := ⟨fun p ↦ lt_irrefl _⟩
  have sorted : (d.slices.occurring.map m).Pairwise lt := d.ordered_occurring.map m (fun a b h ↦ order a b h)
  have events : d.slices.occurring.map m = e.slices.occurring :=
    sorted.eq_of_mem_iff e.ordered_occurring fun b ↦ iff_of_true
      (List.mem_map.mpr ⟨m.symm b,d.mem_occurring _,m.apply_symm_apply b⟩) (e.mem_occurring b)
  apply d.slices.readWord_eq_of_rankedFeatures_eq e.slices
  apply d.slices.rankedFeatures_of_continuation m _ e.slices events
  intro A B hit
  obtain ⟨letter,counts⟩ := features A B hit
  exact ⟨A.leftContext.length_eq_sum_ncard.trans (counts.trans B.leftContext.length_eq_sum_ncard.symm),letter⟩

end Turaev94.RibbonGraphs.StandardProjection
