/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlWord

/-!
# Horizontal event decompositions of ribbon words

Composition concatenates strips. A tensor is read with all the left events first and
all the right events second. A twist uses two extrema and a downward crossing.
-/

@[expose] public section

namespace Turaev94.SlicedDiagram

open CategoryTheory RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {a b c d a' b' c' d' : List (SignedColor C)}

/-- Change the spelling of a pair of signed boundaries. -/
def castBoundary (hs : a = a') (ht : b = b') (D : SlicedDiagram a b) : SlicedDiagram a' b' :=
  hs ▸ ht ▸ D

/-- Concatenate two event decompositions in increasing height. -/
def append {a b : List (SignedColor C)} (D : SlicedDiagram a b) (E : SlicedDiagram b c) :
    SlicedDiagram a c :=
  match D with
  | .vertical _ => E
  | .step l r f rest => .step l r f (append rest E)

/-- Put vertical strands on both sides of every event. -/
def pad (L R : List (SignedColor C)) {a b : List (SignedColor C)} (D : SlicedDiagram a b) :
    SlicedDiagram ((L ++ a) ++ R) ((L ++ b) ++ R) :=
  match D with
  | .vertical s => .vertical _
  | .step l r f rest =>
    (.step (L++l) (r++R) f ((pad L R rest).castBoundary (by simp only [List.append_assoc]) rfl)
      : SlicedDiagram _ _).castBoundary (by simp only [List.append_assoc]) rfl

/-- Place the events on one side in the lower strips and those on the other in the upper strips. -/
def juxtapose (D : SlicedDiagram a b) (E : SlicedDiagram c d) : SlicedDiagram (a++c) (b++d) :=
  (D.pad [] c).append ((E.pad b []).castBoundary (List.append_nil _) (List.append_nil _))

/-- A single isolated elementary event. -/
def single (f : SliceEvent a b) : SlicedDiagram a b :=
  (.step [] [] f (.vertical _) : SlicedDiagram _ _).castBoundary (List.append_nil _) (List.append_nil _)

/-- Three strips through the blackboard twist, with its upward branch on the left at the crossing. -/
def downwardCurl (s : CrossingSign) (V : C) : SlicedDiagram [down V] [down V] :=
  .step [] [down V] (.cupNeg V) <|
    .step [up V] [] (.generator (.x s V V)) <|
    .step [] [down V] (.generator (.cap V)) (.vertical _)

/-- Elementary events for a downward twist and for each single-feature generator. -/
def ofGenerator (e : RibbonGenerator a b) : SlicedDiagram a b := by
  cases e with
  | twist s V => exact downwardCurl s V
  | x s V W => exact single (.generator (.x s V W))
  | z s V W => exact single (.generator (.z s V W))
  | cup V => exact single (.generator (.cup V))
  | cap V => exact single (.generator (.cap V))
  | coupon f => exact single (.generator (.coupon f))

/-- Decompose a typed word into single-event strips, expanding every twist as a curl. -/
def ofWord {a b : List (SignedColor C)} (w : RibbonWord a b) : SlicedDiagram a b :=
  match w with
  | .id a => .vertical a
  | .ofGenerator e => ofGenerator e
  | .comp u v => (ofWord u).append (ofWord v)
  | .tensor u v => (ofWord u).juxtapose (ofWord v)

-- Transport along list associativity occurs in the type of every padded strip.
-- Keeping the boundary indices in the relation lets the coherence proof use the
-- same tensor and composition congruences on both sides of each transport.
inductive Related : {a b c d : List (SignedColor C)} → RibbonWord a b → RibbonWord c d → Prop
  | mk {a b : List (SignedColor C)} {f g : RibbonWord a b} (h : WordEquiv false f g) : Related f g

theorem Related.equiv {f g : RibbonWord a b} (h : Related f g) : WordEquiv false f g := by
  cases h with | mk h => exact h

theorem Related.refl (f : RibbonWord a b) : Related f f := .mk (.refl _)

theorem Related.symm {f : RibbonWord a b} {g : RibbonWord c d} (h : Related f g) :
    Related g f := by cases h with | mk h => exact .mk h.symm

theorem Related.trans {f : RibbonWord a b} {g : RibbonWord c d} {k : RibbonWord a' b'}
    (h : Related f g) (h' : Related g k) : Related f k := by
  cases h with | mk h =>
    cases h' with | mk h' => exact .mk (h.trans h')

theorem Related.comp {f : RibbonWord a b} {g : RibbonWord b c}
    {f' : RibbonWord a' b'} {g' : RibbonWord b' c'} (h : Related f f') (k : Related g g') :
    Related (f.comp g) (f'.comp g') := by
  cases h with | mk h =>
    cases k with | mk k => exact .mk (.comp h k)

theorem Related.tensor {f : RibbonWord a b} {g : RibbonWord c d}
    {f' : RibbonWord a' b'} {g' : RibbonWord c' d'} (h : Related f f') (k : Related g g') :
    Related (f.tensor g) (f'.tensor g') := by
  cases h with | mk h =>
    cases k with | mk k => exact .mk (.tensor h k)

private theorem related_cast (f : RibbonWord a b) (hs : a = a') (ht : b = b') :
    Related (f.castBoundary hs ht) f := by subst a' b'; exact .refl _

private theorem related_word_cast (D : SlicedDiagram a b) (hs : a = a') (ht : b = b') :
    Related (D.castBoundary hs ht).word D.word := by subst a' b'; exact .refl _

private theorem related_assoc (f : RibbonWord a b) (g : RibbonWord c d) (h : RibbonWord a' b') :
    Related ((f.tensor g).tensor h) (f.tensor (g.tensor h)) :=
  (related_cast _ _ _).symm.trans (.mk (.tensorAssoc f g h))

theorem related_right_unit (f : RibbonWord a b) : Related (f.tensor (.id [])) f :=
  (related_cast _ _ _).symm.trans (.mk (.tensorUnitRight f))

theorem pad_step (L R l r : List (SignedColor C)) (f : RibbonWord a b) :
    Related (((RibbonWord.id (L++l)).tensor f).tensor (RibbonWord.id (r++R)))
      (((RibbonWord.id L).tensor (((RibbonWord.id l).tensor f).tensor (RibbonWord.id r))).tensor (RibbonWord.id R)) := by
  have h := ((Related.mk (WordEquiv.tensorId L l)).symm.tensor (Related.refl f)).tensor
    (Related.mk (WordEquiv.tensorId r R)).symm
  exact h.trans ((related_assoc _ _ _).symm.trans
    ((((related_assoc _ _ _).tensor (.refl _)).trans (related_assoc _ _ _)).tensor (.refl _)))

theorem left_comp (L : List (SignedColor C)) (f : RibbonWord a b) (g : RibbonWord b c) :
    Related (((RibbonWord.id L).tensor f).comp ((RibbonWord.id L).tensor g)) ((RibbonWord.id L).tensor (f.comp g)) :=
  (Related.mk (.interchange (RibbonWord.id L) (RibbonWord.id L) f g)).symm.trans
    ((Related.mk (.compId _)).tensor (.refl _))

theorem right_comp (f : RibbonWord a b) (g : RibbonWord b c) (R : List (SignedColor C)) :
    Related ((f.tensor (RibbonWord.id R)).comp (g.tensor (RibbonWord.id R))) ((f.comp g).tensor (RibbonWord.id R)) :=
  (Related.mk (.interchange f g (RibbonWord.id R) (RibbonWord.id R))).symm.trans
    ((Related.refl _).tensor (.mk (.compId _)))

/-- The word of a padded diagram is the original word flanked by identities. -/
theorem pad_word (L R : List (SignedColor C)) (D : SlicedDiagram a b) :
    WordEquiv false (D.pad L R).word (((RibbonWord.id L).tensor D.word).tensor (RibbonWord.id R)) := by
  induction D with
  | vertical s =>
    exact ((WordEquiv.tensor (.tensorId L s) (.refl (RibbonWord.id R))).trans (.tensorId (L++s) R)).symm
  | step l r f rest ih =>
    apply Related.equiv
    refine (related_word_cast _ _ _).trans ?_
    apply Related.trans (Related.comp (pad_step L R l r f.word)
      ((related_word_cast _ _ _).trans (.mk ih)))
    exact (right_comp _ _ R).trans ((left_comp L _ _).tensor (.refl _))

theorem append_word (D : SlicedDiagram a b) (E : SlicedDiagram b c) :
    WordEquiv false (D.append E).word (D.word.comp E.word) := by
  induction D with
  | vertical => exact (WordEquiv.idComp _).symm
  | step l r f rest ih =>
    exact (WordEquiv.comp (.refl _) (ih E)).trans (WordEquiv.assoc ..).symm

/-- The two serialized blocks read the tensor by interchange. -/
theorem juxtapose_word (D : SlicedDiagram a b) (E : SlicedDiagram c d) :
    WordEquiv false (D.juxtapose E).word (D.word.tensor E.word) := by
  refine (append_word ..).trans ?_
  apply Related.equiv
  have hl := (Related.mk (pad_word [] c D)).trans
    ((Related.mk (.tensorUnitLeft D.word)).tensor (.refl (RibbonWord.id c)))
  have hr := (related_word_cast (E.pad b []) (List.append_nil _) (List.append_nil _)).trans
    ((Related.mk (pad_word b [] E)).trans (related_right_unit _))
  exact (hl.comp hr).trans ((Related.mk (.interchange D.word (RibbonWord.id b) (RibbonWord.id c) E.word)).symm.trans
    ((Related.mk (.compId _)).tensor (.mk (.idComp _))))

theorem single_word (f : SliceEvent a b) : WordEquiv false (single f).word f.word := by
  apply Related.equiv
  exact (related_word_cast _ _ _).trans ((Related.mk (.compId _)).trans
    ((related_right_unit _).trans (.mk (.tensorUnitLeft _))))

theorem downwardCurl_word (s : CrossingSign) (V : C) :
    WordEquiv false (downwardCurl s V).word (RibbonWord.twist s V) := by
  apply WordEquiv.trans _ (RibbonWord.downwardCurl_equiv_twist s V)
  exact .comp (.tensor (.tensorUnitLeft _) (.refl _))
    (.comp (.tensorUnitRight _) ((WordEquiv.compId _).trans (.tensor (.tensorUnitLeft _) (.refl _))))

/-- Every word has an event decomposition modulo the coupon-free word relations. -/
theorem ofWord_word (w : RibbonWord a b) : WordEquiv false (ofWord w).word w := by
  induction w with
  | id => exact .refl _
  | ofGenerator e =>
    cases e with
    | twist s V => exact downwardCurl_word s V
    | x s V W => exact single_word (.generator (.x s V W))
    | z s V W => exact single_word (.generator (.z s V W))
    | cup V => exact single_word (.generator (.cup V))
    | cap V => exact single_word (.generator (.cap V))
    | coupon f => exact single_word (.generator (.coupon f))
  | comp f g hf hg => exact (append_word ..).trans (.comp hf hg)
  | tensor f g hf hg => exact (juxtapose_word ..).trans (.tensor hf hg)

end Turaev94.SlicedDiagram
