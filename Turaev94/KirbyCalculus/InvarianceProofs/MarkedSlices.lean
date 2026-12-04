/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.LetterEvaluation

/-!
# Interpreting a horizontal slice with its fixed context

Both interpretations have the same central event and the same ordered
neighboring branch points. The commuting square for the whole slice follows
by tensoring the square of the event with the identities on both sides.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.AnnularInterpretation

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection SignedColor TauCeti
open scoped StrandMark

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G : ColoredRibbonSurface C [] []} (z : ∀ a, StrandDuality (G.annulusColor a))
  {D : StandardProjection G}

/-- Change the description of the same cut without moving any branch points. -/
def cutCongr {H : ColoredRibbonSurface C [] []} {x y : ℝ} {R S : Set ℝ}
    (L : CutContext H x R) (hx : x = y) (hR : R = S) : CutContext H y S where
  points := L.points
  ordered := L.ordered
  regular := L.regular
  complete p := hx ▸ hR ▸ L.complete p

private theorem left_event (e : Event (markedSurface G)) :
    (eventEquiv z e).left (drawing z D) = e.left (markedDrawing G D) := by
  rcases e with ⟨⟨_ | _,_⟩,_⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨_⟩ <;> rfl

private theorem right_event (e : Event (markedSurface G)) :
    (eventEquiv z e).right (drawing z D) = e.right (markedDrawing G D) := by
  rcases e with ⟨⟨_ | _,_⟩,_⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨_⟩ <;> rfl

/-- Both contexts and the feature of a marked horizontal slice on the new surface. -/
noncomputable def horizontal (S : HorizontalSlice (markedDrawing G D)) : HorizontalSlice (drawing z D) where
  feature := feature z S.feature
  leftContext := cutCongr (cut z S.leftContext)
    (by rw [event_feature, lower_event, upper_event]) (by rw [event_feature, left_event])
  rightContext := cutCongr (cut z S.rightContext)
    (by rw [event_feature, lower_event, upper_event]) (by rw [event_feature, right_event])

variable [BraidedCategory C] [BalancedCategory C]

/-- A pair of actual words on the indicated interpretations of a common marked cut. -/
structure ReadingSquare (s t : List (SignedColor (StrandMark G.surface.Strand))) (u v : WordReading C) : Prop where
  oldBottom : u.1 = s.map (read (unchanged G))
  oldTop : u.2.1 = t.map (read (unchanged G))
  newBottom : v.1 = s.map (read z)
  newTop : v.2.1 = t.map (read z)
  comm : u.onCut _ oldBottom oldTop ≫ (cutIso (strandIso z) t).hom =
    (cutIso (strandIso z) s).hom ≫ v.onCut _ newBottom newTop

namespace ReadingSquare

variable {z} {s t u v : List (SignedColor (StrandMark G.surface.Strand))}
  {w x w' x' : WordReading C}

/-- Juxtaposition of two reading squares. -/
theorem tensor (h : ReadingSquare z s t w w') (k : ReadingSquare z u v x x') :
    ReadingSquare z (s ++ u) (t ++ v) (w.tensor x) (w'.tensor x') := by
  have append {f : SignedColor (StrandMark G.surface.Strand) → SignedColor C} {a b : List (SignedColor (StrandMark G.surface.Strand))} {c d : List (SignedColor C)} (hc : c = a.map f) (hd : d = b.map f) :
      c ++ d = (a ++ b).map f := by rw [hc, hd, List.map_append]
  refine ⟨append h.oldBottom k.oldBottom, append h.oldTop k.oldTop,
    append h.newBottom k.newBottom, append h.newTop k.newTop, ?_⟩
  rw [WordReading.onCut_tensor _ _ _ h.oldBottom h.oldTop k.oldBottom k.oldTop
    (append h.oldBottom k.oldBottom) (append h.oldTop k.oldTop),
    WordReading.onCut_tensor _ _ _ h.newBottom h.newTop k.newBottom k.newTop
      (append h.newBottom k.newBottom) (append h.newTop k.newTop)]
  exact cutTensor_naturality _ h.comm k.comm

private theorem vertical (s : List (SignedColor (StrandMark G.surface.Strand))) (a b : List (SignedColor C))
    (ha : a = s.map (read (unchanged G))) (hb : b = s.map (read z)) :
    ReadingSquare z s s ⟨a,a,.id a⟩ ⟨b,b,.id b⟩ := by
  refine ⟨ha,ha,hb,hb,?_⟩
  rw [WordReading.onCut_id, WordReading.onCut_id, Category.id_comp, Category.comp_id]

/-- The local evaluations of the two geometric features intertwine. -/
private theorem event (D : StandardProjection G) (e : LocalFeature (markedSurface G)) :
    ReadingSquare z e.read.1 e.read.2.1 (feature (unchanged G) e).read (feature z e).read := by
  let l := MarkedLetter.ofFeature e
  have eq := MarkedLetter.markedWord_ofFeature e
  rw [← MarkedLetter.interpretedWord_ofFeature D, ← MarkedLetter.interpretedWord_ofFeature D, ← eq]
  exact ⟨l.bottom_read _, l.top_read _, l.bottom_read _, l.top_read _, l.eval_interpretedWord z⟩

end ReadingSquare

/-- The complete horizontal word, including all fixed neighbors, intertwines. -/
theorem horizontal_square (S : HorizontalSlice (markedDrawing G D)) :
    ReadingSquare z S.bottom S.top ⟨_,_,(horizontal (unchanged G) S).word⟩ ⟨_,_,(horizontal z S).word⟩ :=
  ((ReadingSquare.vertical S.leftContext.colors _ _ (colors_cut (unchanged G) S.leftContext)
    (colors_cut z S.leftContext)).tensor (ReadingSquare.event D S.feature)).tensor
    (ReadingSquare.vertical S.rightContext.colors _ _ (colors_cut (unchanged G) S.rightContext)
      (colors_cut z S.rightContext))

end Turaev94.KirbyCalculus.AnnularInterpretation
