/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection

/-!
# Reading the neighbors of a moving event from its rank

At a singular level the incoming boundary splits into the left cut, the local
input, and the right cut. The horizontal rank of the event recovers the left
cut by taking a prefix and the right cut by dropping the local input as well.
This lets one compare slicings on distinct colored surfaces using only the
ranks and the typed local features.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t s' t' : List (SignedColor C)}
variable {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C s' t'}
variable {D : StandardProjection G} {E : StandardProjection H}

/-- Number of ordinary strands strictly to the left of the isolated event. -/
def HorizontalSlice.rank (S : HorizontalSlice D) : ℕ := S.leftContext.points.length

theorem HorizontalSlice.left_length (S : HorizontalSlice D) : S.leftContext.colors.length = S.rank := by
  simp only [CutContext.colors, List.length_map, List.length_attach, HorizontalSlice.rank]

theorem HorizontalSlice.take_bottom (S : HorizontalSlice D) :
    S.bottom.take S.rank = S.leftContext.colors := by
  rw [← S.left_length, HorizontalSlice.bottom, List.append_assoc, List.take_left]

theorem HorizontalSlice.drop_bottom (S : HorizontalSlice D) :
    S.bottom.drop (S.rank + S.feature.read.1.length) = S.rightContext.colors := by
  rw [← S.left_length, ← List.length_append, HorizontalSlice.bottom, List.drop_left]

/-- A local or composite ribbon word together with its two signed boundary lists. -/
abbrev WordWithBoundary (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :=
  (i : List (SignedColor C)) × (o : List (SignedColor C)) × RibbonWord i o

/-- The ordered geometric ranks together with the local generators, with their
input and output boundaries. -/
noncomputable def Slices.rankedFeatures {a b} : Slices D a b →
    List (ℕ × WordWithBoundary C)
  | .vertical _ => []
  | .step S rest => (S.rank, S.feature.read) :: rest.rankedFeatures

theorem HorizontalSlice.contexts_eq_of_rank_eq (S : HorizontalSlice D) (T : HorizontalSlice E)
    (bot : S.bottom = T.bottom) (rank : S.rank = T.rank) (arity : S.feature.read.1.length =
      T.feature.read.1.length) :
    S.leftContext.colors = T.leftContext.colors ∧ S.rightContext.colors = T.rightContext.colors := by
  rw [← S.take_bottom, ← T.take_bottom, ← S.drop_bottom, ← T.drop_bottom, bot, rank, arity]
  exact ⟨rfl, rfl⟩

private def surround (l r : List (SignedColor C)) (w : WordWithBoundary C) : WordWithBoundary C :=
  ⟨_, _, ((RibbonWord.id l).tensor w.2.2).tensor (.id r)⟩

theorem HorizontalSlice.wordWithBoundary_eq_of_rank_eq (S : HorizontalSlice D) (T : HorizontalSlice E)
    (bot : S.bottom = T.bottom) (rank : S.rank = T.rank) (f : S.feature.read = T.feature.read) :
    (⟨S.bottom, S.top, S.word⟩ : WordWithBoundary C) = ⟨T.bottom, T.top, T.word⟩ := by
  obtain ⟨l, r⟩ := S.contexts_eq_of_rank_eq T bot rank (f ▸ rfl)
  change surround S.leftContext.colors S.rightContext.colors S.feature.read =
    surround T.leftContext.colors T.rightContext.colors T.feature.read
  rw [l, r, f]

private theorem comp_eq {a b c a' b' c' : List (SignedColor C)} (f : RibbonWord a b)
    (g : RibbonWord b c) (f' : RibbonWord a' b') (g' : RibbonWord b' c')
    (h : (⟨a,b,f⟩ : WordWithBoundary C) = ⟨a',b',f'⟩) (j : (⟨b,c,g⟩ : WordWithBoundary C) = ⟨b',c',g'⟩) :
    (⟨a,c,f.comp g⟩ : WordWithBoundary C) = ⟨a',c',f'.comp g'⟩ := by
  cases h
  cases j
  rfl

theorem Slices.wordWithBoundary_eq_of_rankedFeatures_eq {a b} (S : Slices D a b) :
    ∀ {a' b'} (T : Slices E a' b'), a = a' → S.rankedFeatures = T.rankedFeatures →
      (⟨a,b,S.readWord⟩ : WordWithBoundary C) = ⟨a',b',T.readWord⟩ := by
  induction S with
  | vertical a =>
    intro a' b' T bot h
    cases T with
    | vertical => cases bot; rfl
    | step => cases h
  | step S rest ih =>
    intro a' b' T bot h
    cases T with
    | vertical => cases h
    | step T tail =>
      obtain ⟨head, last⟩ := List.cons.inj h
      have first := S.wordWithBoundary_eq_of_rank_eq T bot (congrArg Prod.fst head) (congrArg Prod.snd head)
      exact comp_eq _ _ _ _ first (ih tail (congrArg (fun w : WordWithBoundary C ↦ w.2.1) first) last)

/-- Equal ordered local features at equal horizontal ranks give literally the same
typed word, including all neighboring strands on both sides at every height. -/
theorem Slices.readWord_eq_of_rankedFeatures_eq {a b} (S : Slices D a b) (T : Slices E a b)
    (h : S.rankedFeatures = T.rankedFeatures) : S.readWord = T.readWord := by
  have e := S.wordWithBoundary_eq_of_rankedFeatures_eq T rfl h
  exact eq_of_heq ((Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2)

/-- A model diagram records each local generator together with the number of strands
on its left. -/
def _root_.Turaev94.SlicedDiagram.rankedFeatures {a b : List (SignedColor C)} :
    SlicedDiagram a b → List (ℕ × WordWithBoundary C)
  | .vertical _ => []
  | .step l _ f rest => (l.length, ⟨_, _, f.word⟩) :: rest.rankedFeatures

/-- The elementary slice of a crossing, with arbitrary directions on both branches. -/
def _root_.Turaev94.SliceEvent.crossing (σ : CrossingSign) (a b : SignedColor C) :
    SliceEvent [a,b] [b,a] :=
  match a, b with
  | .down V, .down W => .generator (.x σ V W)
  | .down V, .up W => .generator (.z σ.reverse V W)
  | .up V, .down W => .y σ.reverse V W
  | .up V, .up W => .t σ V W

theorem _root_.Turaev94.SliceEvent.crossing_word (σ : CrossingSign) (a b : SignedColor C) :
    (SliceEvent.crossing σ a b).word = RibbonWord.crossing σ a b := by
  cases a <;> cases b <;> cases σ <;> rfl

private theorem LocalFeature.exists_sliceEvent (F : LocalFeature G) :
    ∃ f : SliceEvent F.read.1 F.read.2.1, f.word = F.read.2.2 := by
  let admits (w : WordWithBoundary C) := ∃ f : SliceEvent w.1 w.2.1, f.word = w.2.2
  change admits F.read
  cases F with
  | crossing p q h hp hq =>
    simp only [LocalFeature.read]
    split <;> exact ⟨.crossing _ _ _, SliceEvent.crossing_word ..⟩
  | minimum p h =>
    simp only [LocalFeature.read]
    split
    · exact ⟨.generator (.cup _), rfl⟩
    · exact ⟨.cupNeg _, rfl⟩
  | maximum p h =>
    simp only [LocalFeature.read]
    split
    · exact ⟨.generator (.cap _), rfl⟩
    · exact ⟨.capNeg _, rfl⟩
  | coupon q => exact ⟨.generator (.coupon (G.couponColor q)), rfl⟩

/-- Forget the embedding while retaining the typed generator, its horizontal rank,
and the exact composite word of every geometric slicing. -/
theorem Slices.exists_slicedDiagram {a b} (S : Slices D a b) :
    ∃ M : SlicedDiagram a b, M.rankedFeatures = S.rankedFeatures ∧ M.word = S.readWord := by
  induction S with
  | vertical a => exact ⟨.vertical a, rfl, rfl⟩
  | step L rest ih =>
    obtain ⟨tail, ranks, word⟩ := ih
    obtain ⟨f, hf⟩ := L.feature.exists_sliceEvent
    refine ⟨.step L.leftContext.colors L.rightContext.colors f tail, ?_, ?_⟩
    · simp only [SlicedDiagram.rankedFeatures, Slices.rankedFeatures, L.left_length, hf]
      exact congrArg (List.cons _) ranks
    · simp only [SlicedDiagram.word, Slices.readWord, HorizontalSlice.word, hf]
      exact congrArg (RibbonWord.comp _) word

end Turaev94.RibbonGraphs.StandardProjection
