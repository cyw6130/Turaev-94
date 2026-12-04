/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.ElementaryWords
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# The local two-strand reading on the sides of a crossing fold

For a complete two-strand chart, the endpoints of the fold can be checked on
the actual core parameters. Completeness locates the two crossing slices and
the incoming boundary forces both ordinary cut contexts to be empty.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
variable {D : StandardProjection G} {E : StandardProjection H}

private theorem crossing_lengths (p q : G.surface.CorePoint) (h hp hq) :
    let f := LocalFeature.crossing p q h hp hq
    f.read.1.length = 2 ∧ f.read.2.1.length = 2 := by
  dsimp only [LocalFeature.read]
  by_cases h : (G.surface.tangent q).1 / (G.surface.tangent q).2 < (G.surface.tangent p).1 / (G.surface.tangent p).2
  · rw [ite_eq_left h]; exact ⟨rfl,rfl⟩
  · rw [ite_eq_right h]; exact ⟨rfl,rfl⟩

private theorem empty_sides (S : HorizontalSlice D) (two : S.bottom.length = 2)
    (arity : S.feature.read.1.length = 2) :
    S.rank = 0 ∧ S.bottom = S.feature.read.1 ∧ S.top = S.feature.read.2.1 := by
  simp only [HorizontalSlice.bottom,List.length_append,arity] at two
  have left : S.leftContext.colors = [] := List.length_eq_zero_iff.mp (by omega)
  have right : S.rightContext.colors = [] := List.length_eq_zero_iff.mp (by omega)
  simp [← S.left_length,left,right,HorizontalSlice.bottom,HorizontalSlice.top]

private theorem empty_ranks {a b} (S : Slices D a b) (h : S.events = []) :
    S.rankedFeatures = [] := by
  cases S with
  | vertical => rfl
  | step => cases h

private theorem single_rank {a b} (S : Slices D a b) (f : LocalFeature G)
    (h : S.events = [f.event]) (size : a.length = 2) (arity : f.read.1.length = 2) :
    S.rankedFeatures = [(0,f.read)] ∧ a = f.read.1 := by
  cases S with
  | vertical => cases h
  | step A tail =>
    obtain ⟨ha,hn⟩ := List.cons.inj h
    obtain rfl := LocalFeature.event_injective ha
    obtain ⟨rank,bottom,_⟩ := empty_sides A size arity
    exact ⟨by simp only [Slices.rankedFeatures,rank,empty_ranks tail hn],bottom⟩

private theorem two_ranks {a b} (S : Slices D a b) (f g : LocalFeature G)
    (h : S.events = [f.event,g.event]) (size : a.length = 2)
    (bot : f.read.1.length = 2) (mid : f.read.2.1.length = 2) (next : g.read.1.length = 2) :
    S.rankedFeatures = [(0,f.read),(0,g.read)] ∧
      S.boundaryAfter 0 = f.read.1 ∧ f.read.2.1 = g.read.1 := by
  cases S with
  | vertical => cases h
  | step A rest =>
    obtain ⟨ha,ht⟩ := List.cons.inj h
    obtain rfl := LocalFeature.event_injective ha
    obtain ⟨rank,bottom,top⟩ := empty_sides A size bot
    obtain ⟨tail,middle⟩ := single_rank rest g ht (top.symm ▸ mid) next
    exact ⟨congrArg₂ List.cons (Prod.ext rank rfl) tail,bottom,top.symm.trans middle⟩

/-- In a two-strand chart a simple fold gives the tangle equivalence for any
colors and directions. Only the two occurring overcrossings, their heights
and opposite slope differences are needed on the nonempty side. -/
theorem wordEquiv_of_two_strand_fold (d : D.SlicedProjection) (e : E.SlicedProjection)
    (size : s.length = 2) (p q p' q' : G.surface.CorePoint)
    (cross : G.surface.Overcrossing p q) (cross' : G.surface.Overcrossing p' q')
    (height : (G.surface.location p).2 < (G.surface.location p').2)
    (only_crossings : ∀ a : Event G, a.Occurs → a = .crossing p q ∨ a = .crossing p' q')
    (empty : ∀ a : Event H, ¬ a.Occurs)
    (slopes : let v (u : G.surface.CorePoint) := (G.surface.tangent u).1 / (G.surface.tangent u).2
      (v p - v q) * (v p' - v q') < 0) :
    WordEquiv false d.readWord e.readWord := by
  let a := Event.crossing p q (G := G)
  let b := Event.crossing p' q' (G := G)
  let lt (i j : Event G) := i.lower D < j.lower D
  have : Std.Antisymm lt := ⟨fun _ _ h k ↦ (lt_asymm h k).elim⟩
  have : Std.Irrefl lt := ⟨fun _ ↦ lt_irrefl _⟩
  have order : d.slices.events.Pairwise lt := d.ordered.imp fun {i _} h ↦ (i.lower_le_upper D).trans_lt h
  have pair : [a,b].Pairwise lt := by simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq, List.Pairwise.nil,and_true]; exact ⟨height,fun _ h ↦ h.elim⟩
  have events := order.eq_of_mem_iff pair fun x ↦ by
    rw [d.complete]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨only_crossings x,fun h ↦ h.elim (fun h ↦ h ▸ cross) (fun h ↦ h ▸ cross')⟩
  have nil : e.slices.events = [] := List.eq_nil_iff_forall_not_mem.mpr fun x h ↦ empty x ((e.complete x).mp h)
  obtain ⟨hp,hq⟩ := d.generic.crossing_regular cross
  obtain ⟨hp',hq'⟩ := d.generic.crossing_regular cross'
  let f := LocalFeature.crossing p q cross hp hq
  let g := LocalFeature.crossing p' q' cross' hp' hq'
  obtain ⟨ranks,cut,colors⟩ := two_ranks d.slices f g events size (crossing_lengths p q cross hp hq).1
    (crossing_lengths p q cross hp hq).2 (crossing_lengths p' q' cross' hp' hq').1
  have same : regularColor G p hp = regularColor G p' hp' ∧ regularColor G q hq = regularColor G q' hq' := by
    dsimp only at slopes
    rcases mul_neg_iff.mp slopes with ⟨u,v⟩ | ⟨u,v⟩
    · dsimp only [f,g,LocalFeature.read] at colors
      rw [ite_eq_left (sub_pos.mp u),ite_eq_right (sub_neg.mp v).not_gt] at colors
      simp only [List.cons.injEq,and_true] at colors
      exact ⟨colors.2,colors.1⟩
    · dsimp only [f,g,LocalFeature.read] at colors
      rw [ite_eq_right (sub_neg.mp u).not_gt,ite_eq_left (sub_pos.mp v)] at colors
      simp only [List.cons.injEq,and_true] at colors
      exact colors
  apply d.slices.wordEquiv_of_crossing_fold e.slices false p q p' q' cross cross' hp hq hp' hq' same.1 same.2 slopes
    [] [] [] []
  · simpa only [List.length_nil,List.nil_append,List.append_nil] using cut
  · exact ranks
  · exact empty_ranks e.slices nil

end Turaev94.RibbonGraphs.StandardProjection
