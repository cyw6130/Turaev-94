/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.Assembly
public import Turaev94.RibbonGraphs.Soundness.MixedCrossing

/-!
# The first internal cut of a sliced projection

Moving the first gap to the stacking plane preserves the realization and the
literal word. On this representative the bottom list has one event and the top
list has all remaining events. Their common boundary is read on the midplane.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.SlicedProjection

open Set CategoryTheory RibbonWord

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private def compositionBoundary {a b : List (SignedColor C)} : RibbonWord a b → Option (List (SignedColor C))
  | .comp (t := m) _ _ => some m
  | _ => none

private theorem ends_eq_of_no_events {a b : List (SignedColor C)} (T : Slices D a b)
    (h : T.events.length = 0) : a = b := by
  cases T with
  | vertical => rfl
  | step => cases h

private theorem boundary_of_single_append {a b c : List (SignedColor C)} (L : Slices D a b)
    (U : Slices D b c) (h : L.events.length = 1) :
    compositionBoundary (L.append U).readWord = some b := by
  cases L with
  | vertical => cases h
  | step F T => exact congrArg some (ends_eq_of_no_events T (Nat.succ.inj h))

private theorem cutBranch_equiv_fin (d : D.SlicedProjection) (i : d.CutIndex)
    (K : CutContext G (d.cutHeight i) univ) : Nonempty (Fin K.points.length ≃ d.CutBranch i) := by
  let f (j : Fin K.points.length) : d.CutBranch i :=
    ⟨K.points.get j, ((K.complete _).mp (List.get_mem _ _)).1⟩
  have ordered : StrictMono (fun j ↦ (G.surface.location (f j).val).1) :=
    fun _ _ lt ↦ K.ordered.rel_get_of_lt lt
  refine ⟨Equiv.ofBijective f ⟨fun _ _ eq ↦ ordered.injective
    (congrArg (fun p : d.CutBranch i ↦ (G.surface.location p.val).1) eq), ?_⟩⟩
  intro p
  obtain ⟨j,eq⟩ := List.mem_iff_get.mp ((K.complete p.val).mpr ⟨p.property,trivial⟩)
  exact ⟨j,Subtype.ext eq⟩

/-- Cut after the first event, with a standard collar, the two actual slice lists,
and their exact event counts on the representative at the stacking height. -/
theorem exists_first_midplane_slices (d : D.SlicedProjection) (h : 2 ≤ d.slices.events.length) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H) (v : E.SlicedProjection)
      (K : CutContext H (1/2) univ) (L : Slices E s K.colors) (U : Slices E K.colors t)
      (ε : ℝ), H.isotopyClass = d.realization ∧ v.readWord = d.readWord ∧
      v.slices = L.append U ∧ L.events.length = 1 ∧ U.events.length + 1 = d.slices.events.length ∧
      0 < ε ∧ ∀ z, |z-1/2| ≤ ε → {p ∈ H.surface.support | p.2.2 = z} =
        ⋃ k : Fin K.points.length, standardInterval k z := by
  let i : d.CutIndex := ⟨0, by omega⟩
  obtain ⟨H,E,v,j,n,e,ε,realized,word,index,half,extents,pos,collar,_⟩ :=
    d.exists_sliced_midplane_cut_collar i
  obtain ⟨K⟩ := v.nonempty_cutContext_cutHeight j
  have gap := v.cutHeight_mem_cutGap j
  rw [half] at K gap
  obtain ⟨L,U,split,lo,hi⟩ := v.exists_slices_at_cut j gap K
  have len := congrArg List.length extents
  simp only [eventExtents,List.length_map] at len
  have first : j.val = 0 := index
  have nlo : L.events.length = 1 := by rw [lo,List.length_take,first,len]; omega
  have nhi : U.events.length + 1 = d.slices.events.length := by rw [hi,List.length_drop,first,len]; omega
  obtain ⟨A⟩ := d.nonempty_cutContext_cutHeight i
  refine ⟨H,E,v,K,L,U,ε,realized,word,split,nlo,nhi,pos,?_⟩
  intro z hz
  have card : n = K.points.length := by
    obtain ⟨B,T,orig,below,_⟩ := d.exists_slices_at_cut i (d.cutHeight_mem_cutGap i) A
    have one : B.events.length = 1 := by rw [below,List.length_take]; dsimp [i]; omega
    have eq := congrArg compositionBoundary word
    change compositionBoundary v.slices.readWord = compositionBoundary d.slices.readWord at eq
    rw [split,orig,boundary_of_single_append L U nlo,boundary_of_single_append B T one] at eq
    have size := congrArg List.length (Option.some.inj eq)
    simp only [CutContext.colors,List.length_map,List.length_attach] at size
    obtain ⟨f⟩ := cutBranch_equiv_fin d i A
    exact (Fin.equiv_iff_eq.mp ⟨e.trans f.symm⟩).trans size.symm
  exact (collar z hz).trans (congrArg (fun m ↦ ⋃ k : Fin m, standardInterval k z) card)

/-- The categorical induction implication for a stack whose two read words are
those of the lower and upper slice lists. -/
theorem realization_eq_evalInGeom_of_cut_stack (M : RibbonGraphCategoryData C)
    (d : D.SlicedProjection) {u : List (SignedColor C)}
    {L : ColoredRibbonSurface C s u} {U : ColoredRibbonSurface C u t}
    {P : StandardProjection L} {Q : StandardProjection U} (l : P.SlicedProjection)
    (r : Q.SlicedProjection) {H K : ColoredRibbonSurface C s t} {E : StandardProjection K}
    (v : E.SlicedProjection) (lo : Slices E s u) (hi : Slices E u t)
    (realized : H.isotopyClass = d.realization) (stack : Nonempty (StackedRepresentative L U H))
    (word : v.readWord = d.readWord) (split : v.slices = lo.append hi)
    (leftWord : l.readWord = lo.readWord) (rightWord : r.readWord = hi.readWord)
    (hl : cast (M.same s u).symm l.realization = M.evalInGeom l.readWord)
    (hr : cast (M.same u t).symm r.realization = M.evalInGeom r.readWord) :
    cast (M.same s t).symm d.realization = M.evalInGeom d.readWord := by
  let := M.category
  let := M.monoidal
  rw [← realized,(M.stack L U).2 H stack,← word]
  change cast (M.same s u).symm l.realization ≫ cast (M.same u t).symm r.realization =
    M.evalInGeom v.slices.readWord
  rw [hl,hr,leftWord,rightWord,split]
  exact (lo.evalInGeom_append (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append hi).symm

end Turaev94.RibbonGraphs.StandardProjection.SlicedProjection
