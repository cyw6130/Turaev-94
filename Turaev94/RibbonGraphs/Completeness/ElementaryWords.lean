/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.LevelExchange
public import Turaev94.RibbonGraphs.Completeness.TripleWords
import Turaev94.RibbonGraphs.Completeness.CouponSlideWords
import Turaev94.RibbonGraphs.Completeness.CurlWords
import Turaev94.RibbonGraphs.ProjectionProofs.LocalMoves

/-!
# Elementary word changes inside a geometric slicing

The two opposite crossings of a tangency have the same horizontal rank.
The two branches of a positive cup and cap differ in rank by one at a
zigzag. Opposite curls cancel, and the geometric three-band model supplies
the braid relation for each orientation of the strands.
Each statement admits arbitrary left and right strands, prefix and suffix.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory SignedColor RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t s' t' a b : List (SignedColor C)}
variable {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C s' t'}
variable {D : StandardProjection G} {E : StandardProjection H}

private def bothCrossings (σ : CrossingSign) (u v : SignedColor C) : SlicedDiagram [u,v] [u,v] :=
  .step [] [] (.crossing σ u v) (.step [] [] (.crossing σ.reverse v u) (.vertical _))

private theorem erase_units {mode : Bool} {u v w z : SignedColor C} (f : RibbonWord [u,v] [w,z]) :
    WordEquiv mode (((RibbonWord.id []).tensor f).tensor (.id [])) f :=
  (WordEquiv.tensorUnitRight _).trans (.tensorUnitLeft _)

/-- Cancellation at a tangency for either crossing sign and all strand directions. The ordinary strands and the rest of the diagram are retained. -/
theorem Slices.wordEquiv_of_crossing_pair (S : Slices D a b) (T : Slices E a b) (mode : Bool)
    (σ : CrossingSign) (u v : SignedColor C)
    (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ [u,v]) ++ r)
    (hs : S.rankedFeatures = before ++
      [(l.length, ⟨_,_, crossing σ u v⟩), (l.length, ⟨_,_, crossing σ.reverse v u⟩)] ++ after)
    (ht : T.rankedFeatures = before ++ after) : WordEquiv mode S.readWord T.readWord := by
  have cancel : WordEquiv mode ((crossing σ u v).comp (crossing σ.reverse v u)) (.id [u,v]) := by
    cases u with
    | down V =>
      cases v with
      | down W => exact WordEquiv.crossing_down_down_cancel σ V W
      | up W => exact WordEquiv.crossing_down_up_cancel σ V W
    | up V =>
      cases v with
      | down W => exact WordEquiv.crossing_up_down_cancel σ V W
      | up W => exact WordEquiv.crossing_up_up_cancel σ V W
  refine S.wordEquiv_of_diagram_move T (bothCrossings σ u v) (.vertical [u,v]) ?_ l r before after cut ?_ ?_
  · simp only [bothCrossings, SlicedDiagram.word, SliceEvent.crossing_word]
    exact ((erase_units _).comp ((WordEquiv.compId _).trans (erase_units _))).trans cancel
  · simpa only [bothCrossings, SlicedDiagram.rankedFeatures, SliceEvent.crossing_word, List.map_cons,
      List.map_nil, List.length_nil, Nat.add_zero] using hs
  · simpa only [SlicedDiagram.rankedFeatures, List.map_nil, List.append_nil] using ht

/-- On the two-crossing side of a simple tangency, the same branch stays in front.
Opposite differences of the two height slopes select inverse crossing words. -/
theorem Slices.wordEquiv_of_crossing_fold (S : Slices D a b) (T : Slices E a b) (mode : Bool)
    (p q p' q' : G.surface.CorePoint) (over : G.surface.Overcrossing p q)
    (over' : G.surface.Overcrossing p' q') (hp : (G.surface.tangent p).2 ≠ 0)
    (hq : (G.surface.tangent q).2 ≠ 0) (hp' : (G.surface.tangent p').2 ≠ 0)
    (hq' : (G.surface.tangent q').2 ≠ 0)
    (front : regularColor G p hp = regularColor G p' hp') (back : regularColor G q hq = regularColor G q' hq')
    (slopes : let slope (u : G.surface.CorePoint) := (G.surface.tangent u).1 / (G.surface.tangent u).2
      (slope p - slope q) * (slope p' - slope q') < 0)
    (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ (LocalFeature.crossing p q over hp hq).read.1) ++ r)
    (hs : S.rankedFeatures = before ++ [(l.length, (LocalFeature.crossing p q over hp hq).read),
      (l.length, (LocalFeature.crossing p' q' over' hp' hq').read)] ++ after)
    (ht : T.rankedFeatures = before ++ after) : WordEquiv mode S.readWord T.readWord := by
  dsimp only at slopes
  rcases mul_neg_iff.mp slopes with ⟨first, second⟩ | ⟨first, second⟩
  · have h := sub_pos.mp first
    have k := (sub_neg.mp second).not_gt
    simp only [LocalFeature.read, ite_eq_left h, ite_eq_right k] at cut hs
    erw [← front, ← back] at hs
    exact S.wordEquiv_of_crossing_pair T mode .pos _ _ l r before after cut hs ht
  · have h := (sub_neg.mp first).not_gt
    have k := sub_pos.mp second
    simp only [LocalFeature.read, ite_eq_right h, ite_eq_left k] at cut hs
    erw [← front, ← back] at hs
    exact S.wordEquiv_of_crossing_pair T mode .neg _ _ l r before after cut hs ht

private def zigzag (dir : SignedColor C) : SlicedDiagram [dir] [dir] :=
  match dir with
  | down V => .step [] [down V] (.generator (.cup V))
      (.step [down V] [] (.generator (.cap V)) (.vertical _))
  | up V => .step [up V] [] (.generator (.cup V))
      (.step [] [up V] (.generator (.cap V)) (.vertical _))

private theorem zigzag_word (mode : Bool) (dir : SignedColor C) :
    WordEquiv mode (zigzag dir).word (.id [dir]) := by
  cases dir with
  | down V =>
    apply WordEquiv.trans _ (.tangle (.snakeDown V))
    exact ((WordEquiv.tensorUnitLeft _).tensor (.refl _)).comp
      ((WordEquiv.compId _).trans (.tensorUnitRight _))
  | up V =>
    apply WordEquiv.trans _ (.tangle (.snakeUp V))
    exact (WordEquiv.tensorUnitRight _).comp
      ((WordEquiv.compId _).trans ((WordEquiv.tensorUnitLeft _).tensor (.refl _)))

/-- The two fundamental zigzags of I.(3.2.b–c), with all neighboring strands.
The cup shifts past the continuing strand on the side prescribed by its direction. -/
theorem Slices.wordEquiv_of_zigzag (S : Slices D a b) (T : Slices E a b) (mode : Bool)
    (V : C) (upward : Bool) (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ [if upward then up V else down V]) ++ r)
    (hs : S.rankedFeatures = before ++
      [(l.length + (if upward then 1 else 0), ⟨_,_,cup V⟩),
       (l.length + (if upward then 0 else 1), ⟨_,_,cap V⟩)] ++ after)
    (ht : T.rankedFeatures = before ++ after) : WordEquiv mode S.readWord T.readWord := by
  let dir := if upward then up V else down V
  apply S.wordEquiv_of_diagram_move T (zigzag dir) (.vertical [dir]) (zigzag_word mode dir)
    l r before after cut
  · cases upward <;> simpa [dir, zigzag, SlicedDiagram.rankedFeatures, SliceEvent.word] using hs
  · simpa only [SlicedDiagram.rankedFeatures, List.map_nil, List.append_nil] using ht

private def curlDiagram (σ : CrossingSign) (V : C) : SlicedDiagram [down V] [down V] :=
  .step [] [down V] (.cupNeg V)
    (.step [up V] [] (.generator (.x σ V V))
      (.step [] [down V] (.generator (.cap V)) (.vertical _)))

private theorem curlDiagram_word (mode : Bool) (σ : CrossingSign) (V : C) :
    WordEquiv mode (curlDiagram σ V).word (downwardCurl σ V) := by
  apply WordEquiv.comp ((WordEquiv.tensorUnitLeft _).tensor (.refl _))
  apply WordEquiv.comp (WordEquiv.tensorUnitRight _)
  exact (WordEquiv.compId _).trans ((WordEquiv.tensorUnitLeft _).tensor (.refl _))

/-- Cancel the six ranked features of an opposite-curl pair of Figure I.4.14,
including the strands and unchanged slices on both sides of the local picture. -/
theorem Slices.wordEquiv_of_curl_pair (S : Slices D a b) (T : Slices E a b) (mode : Bool)
    (σ : CrossingSign) (V : C) (l r : List (SignedColor C))
    (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ [down V]) ++ r)
    (hs : S.rankedFeatures = before ++
      [(l.length, ⟨_, _, cupNeg V⟩), (l.length+1, ⟨_, _, xCross σ V V⟩),
       (l.length, ⟨_, _, cap V⟩), (l.length, ⟨_, _, cupNeg V⟩),
       (l.length+1, ⟨_, _, xCross σ.reverse V V⟩), (l.length, ⟨_, _, cap V⟩)] ++ after)
    (ht : T.rankedFeatures = before ++ after) : WordEquiv mode S.readWord T.readWord := by
  let A := curlDiagram σ V
  let B := curlDiagram σ.reverse V
  have e := (A.stack_word B mode).trans
    (((curlDiagram_word mode σ V).comp (curlDiagram_word mode σ.reverse V)).trans
      (WordEquiv.curl_comp_reverse σ V))
  apply S.wordEquiv_of_diagram_move T (A.stack B) (.vertical _) e l r before after cut
  · simpa only [A, B, SlicedDiagram.stack_rankedFeatures, curlDiagram, SlicedDiagram.rankedFeatures,
      SliceEvent.word, List.length_cons, List.length_nil,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, Nat.add_zero] using hs
  · simpa only [SlicedDiagram.rankedFeatures, List.map_nil, List.append_nil] using ht

/-- Insert the oriented geometric resolutions of an ordinary triple crossing into any
common prefix, suffix, and horizontal context, in either move system. -/
theorem Slices.wordEquiv_of_triple (S : Slices D a b) (T : Slices E a b) (mode : Bool)
    (u v w : SignedColor C)
    {P : StandardProjection (TriplePoint.tangle (TriplePoint.bias true) u v w).val}
    {Q : StandardProjection (TriplePoint.tangle (TriplePoint.bias false) u v w).val}
    (d : P.SlicedProjection) (e : Q.SlicedProjection)
    (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ [u,v,w]) ++ r)
    (hs : S.rankedFeatures = before ++ (d.slices.rankedFeatures.map (fun p ↦ (l.length + p.1,p.2))) ++ after)
    (ht : T.rankedFeatures = before ++ (e.slices.rankedFeatures.map (fun p ↦ (l.length + p.1,p.2))) ++ after) :
    WordEquiv mode S.readWord T.readWord :=
  S.wordEquiv_of_local_move T d.slices e.slices
    (TriplePoint.orientedTriple_realization_eq_and_wordEquiv mode u v w d e).2 l r before after cut hs ht

/-- Insert the downward geometric resolutions of an ordinary triple crossing into any
common prefix, suffix, and horizontal context, in either move system. -/
theorem Slices.wordEquiv_of_downward_triple (S : Slices D a b) (T : Slices E a b) (mode : Bool)
    (U V W : C)
    {P : StandardProjection (TriplePoint.tangle (TriplePoint.bias true) (down U) (down V) (down W)).val}
    {Q : StandardProjection (TriplePoint.tangle (TriplePoint.bias false) (down U) (down V) (down W)).val}
    (d : P.SlicedProjection) (e : Q.SlicedProjection)
    (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ [down U,down V,down W]) ++ r)
    (hs : S.rankedFeatures = before ++ (d.slices.rankedFeatures.map (fun p ↦ (l.length + p.1,p.2))) ++ after)
    (ht : T.rankedFeatures = before ++ (e.slices.rankedFeatures.map (fun p ↦ (l.length + p.1,p.2))) ++ after) :
    WordEquiv mode S.readWord T.readWord :=
  S.wordEquiv_of_triple T mode (down U) (down V) (down W) d e l r before after cut hs ht

end Turaev94.RibbonGraphs.StandardProjection
