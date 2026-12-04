/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.MarkedSlices

/-!
# Complete readings before and after annulus reversal

Interpret every step of a marked slicing twice. The boundary isomorphisms
cancel at the internal cuts. At the empty exterior cuts they are identities,
so the two geometric words have equal evaluation.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.AnnularInterpretation

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti
open scoped StrandMark

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}
  (z : ∀ a, StrandDuality (G.annulusColor a))

private def prepend {H : ColoredRibbonSurface C [] []} {B : StandardProjection H}
    (S : HorizontalSlice B) {s t u} (hs : S.bottom = s) (ht : S.top = t) (v : Slices B t u) : Slices B s u :=
  hs ▸ Slices.step S (ht.symm ▸ v)

private theorem events_prepend {H : ColoredRibbonSurface C [] []} {B : StandardProjection H}
    (S : HorizontalSlice B) {s t u} (hs : S.bottom = s) (ht : S.top = t) (v : Slices B t u) :
    (prepend S hs ht v).events = S.feature.event :: v.events := by subst s; subst t; rfl

variable [BraidedCategory C] [BalancedCategory C]

private theorem eval_prepend {H : ColoredRibbonSurface C [] []} {B : StandardProjection H}
    (S : HorizontalSlice B) {s t u} (hs : S.bottom = s) (ht : S.top = t) (v : Slices B t u) :
    evalWord (prepend S hs ht v).readWord =
      (eqToHom (congrArg boundaryObject hs.symm) ≫ evalWord S.word ≫ eqToHom (congrArg boundaryObject ht)) ≫
        evalWord v.readWord := by
  subst s; subst t
  simp only [prepend, Slices.readWord, evalWord, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem exists_interpreted_slices {s t} (v : Slices (markedDrawing G D) s t) :
    ∃ (a : Slices (drawing (unchanged G) D) (s.map (read (unchanged G))) (t.map (read (unchanged G))))
      (b : Slices (drawing z D) (s.map (read z)) (t.map (read z))),
      a.events = v.events.map (eventEquiv (unchanged G)) ∧ b.events = v.events.map (eventEquiv z) ∧
      evalWord a.readWord ≫ (cutIso (strandIso z) t).hom = (cutIso (strandIso z) s).hom ≫ evalWord b.readWord := by
  induction v with
  | vertical s => exact ⟨.vertical _,.vertical _,rfl,rfl, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  | step S _ ih =>
    obtain ⟨a,b,ha,hb,comm⟩ := ih
    let square := horizontal_square z S
    let A := horizontal (unchanged G) S
    let B := horizontal z S
    refine ⟨prepend A square.oldBottom square.oldTop a, prepend B square.newBottom square.newTop b, ?_, ?_, ?_⟩
    · rw [events_prepend, ha]
      exact congrArg (· :: _) (event_feature (unchanged G) S.feature)
    · rw [events_prepend, hb]
      exact congrArg (· :: _) (event_feature z S.feature)
    · rw [eval_prepend, eval_prepend]
      change (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
      rw [Category.assoc, comm, ← Category.assoc]
      exact congrArg (· ≫ evalWord b.readWord) square.comm |>.trans (Category.assoc ..)

omit [BraidedCategory C] [BalancedCategory C] in
private theorem complete_interpretation (hg : D.IsGeneric) (d : (markedDrawing G D).SlicedProjection)
    (v : Slices (drawing z D) [] []) (hv : v.events = d.slices.events.map (eventEquiv z)) :
    ∃ e : (drawing z D).SlicedProjection, e.slices = v := by
  refine ⟨⟨hg.changeAnnuli _ _ _, v, ?_, ?_⟩, rfl⟩
  · intro f
    obtain ⟨e,rfl⟩ := (eventEquiv z).surjective f
    rw [hv, List.mem_map_of_injective (eventEquiv z).injective, d.complete]
    exact (occurs_event z e).symm
  · rw [hv, List.pairwise_map]
    simpa only [upper_event, lower_event] using d.ordered

/-- A single completely marked slicing yields two complete geometric slicings with equal evaluation. -/
theorem exists_slicedProjection_eval_eq (hg : D.IsGeneric) (d : (markedDrawing G D).SlicedProjection) :
    ∃ (a : (drawing (unchanged G) D).SlicedProjection) (b : (drawing z D).SlicedProjection),
      a.evalDiagram = b.evalDiagram := by
  obtain ⟨a,b,ha,hb,comm⟩ := exists_interpreted_slices z d.slices
  obtain ⟨e,he⟩ := complete_interpretation (unchanged G) hg d a ha
  obtain ⟨f,hf⟩ := complete_interpretation z hg d b hb
  refine ⟨e,f,?_⟩
  change evalWord e.slices.readWord = evalWord f.slices.readWord
  rw [he,hf]
  exact (Category.comp_id _).symm.trans (comm.trans (Category.id_comp _))

end Turaev94.KirbyCalculus.AnnularInterpretation
