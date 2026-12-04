/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.LevelExchange
import Turaev94.RibbonGraphs.Completeness.StrandPass

/-!
# Reading a strand passing across a coupon

Crossing an ordered block of bands gives one crossing per band in left-to-right
order. In Figure I.3.1 this block lies below the coupon on one side and above
the coupon on the other. The two complete words agree modulo the coupon slide,
for either crossing sign and strand orientation. The same construction reads
a strand passing a general local feature, including an extremum.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonGraphs.StandardProjection RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t u : List (SignedColor C)}

/-- Stack two elementary sliced diagrams along a common boundary. -/
def SlicedDiagram.stack : {i j : List (SignedColor C)} → SlicedDiagram i j → SlicedDiagram j u → SlicedDiagram i u
  | _, _, .vertical _, B => B
  | _, _, .step l r f tail, B => .step l r f (tail.stack B)

theorem SlicedDiagram.stack_word (A : SlicedDiagram s t) (B : SlicedDiagram t u) (mode : Bool) :
    WordEquiv mode (A.stack B).word (A.word.comp B.word) := by
  induction A with
  | vertical => exact (WordEquiv.idComp _).symm
  | step l r f tail ih => exact ((WordEquiv.refl _).comp (ih B)).trans (WordEquiv.assoc ..).symm

theorem SlicedDiagram.stack_rankedFeatures (A : SlicedDiagram s t) (B : SlicedDiagram t u) :
    (A.stack B).rankedFeatures = A.rankedFeatures ++ B.rankedFeatures := by
  induction A with
  | vertical => rfl
  | step l r f tail ih => exact congrArg (List.cons _) (ih B)

/-- Retain an ordinary strand on the left of every event of a model. -/
def SlicedDiagram.consStrand (v : SignedColor C) : {i j : List (SignedColor C)} → SlicedDiagram i j →
    SlicedDiagram (v :: i) (v :: j)
  | _, _, .vertical _ => .vertical _
  | _, _, .step l r f tail => .step (v :: l) r f (tail.consStrand v)

theorem SlicedDiagram.consStrand_word (v : SignedColor C) (A : SlicedDiagram s t) (mode : Bool) :
    WordEquiv mode (A.consStrand v).word ((RibbonWord.id [v]).tensor A.word) := by
  induction A with
  | vertical a => exact (WordEquiv.tensorId [v] a).symm
  | step l r f tail ih =>
    have inside := ((WordEquiv.tensorId (coupons := mode) [v] l).symm.tensor (WordEquiv.refl f.word)).trans
      (WordEquiv.tensorAssoc (RibbonWord.id [v]) (.id l) f.word)
    have head := (inside.tensor (WordEquiv.refl (.id r))).trans
      (WordEquiv.tensorAssoc (RibbonWord.id [v]) ((RibbonWord.id l).tensor f.word) (.id r))
    exact (head.comp ih).trans ((WordEquiv.interchange ..).symm.trans ((WordEquiv.idComp _).tensor (.refl _)))

theorem SlicedDiagram.consStrand_rankedFeatures (v : SignedColor C) (A : SlicedDiagram s t) :
    (A.consStrand v).rankedFeatures = A.rankedFeatures.map (fun p ↦ (p.1+1,p.2)) := by
  induction A with
  | vertical => rfl
  | step l r f tail ih => exact congrArg (List.cons _) ih

namespace RibbonGraphs.StandardProjection

/-- The crossings read while the strand of color `a` passes to the right across `s`,
starting at horizontal rank `k`. -/
def blockCrossings (σ : CrossingSign) (a : SignedColor C) (k : ℕ) :
    List (SignedColor C) → List (ℕ × WordWithBoundary C)
  | [] => []
  | b :: bs => (k, ⟨_, _, crossing σ a b⟩) :: blockCrossings σ a (k+1) bs

private theorem shift_blockCrossings (σ : CrossingSign) (a : SignedColor C) (s : List (SignedColor C))
    (m k : ℕ) : (blockCrossings σ a k s).map (fun p ↦ (m + p.1, p.2)) = blockCrossings σ a (m+k) s := by
  induction s generalizing k with
  | nil => rfl
  | cons b bs ih => exact congrArg (List.cons _) (ih (k+1))

private def crossBlock (σ : CrossingSign) (a : SignedColor C) :
    (s : List (SignedColor C)) → SlicedDiagram (a :: s) (s ++ [a])
  | [] => .vertical _
  | b :: bs => .step [] bs (.crossing σ a b) ((crossBlock σ a bs).consStrand b)

private theorem crossBlock_word (σ : CrossingSign) (a : SignedColor C) (s : List (SignedColor C))
    (mode : Bool) : WordEquiv mode (crossBlock σ a s).word (crossRight σ a s) := by
  induction s with
  | nil => exact .refl _
  | cons b bs ih =>
    change WordEquiv mode ((_ : RibbonWord _ _).comp _) ((_ : RibbonWord _ _).comp _)
    apply WordEquiv.comp _ (((crossBlock σ a bs).consStrand_word b mode).trans ((WordEquiv.refl _).tensor ih))
    simp only [SliceEvent.crossing_word]
    exact (WordEquiv.tensorUnitLeft _).tensor (.refl _)

private theorem crossBlock_ranks (σ : CrossingSign) (a : SignedColor C) (s : List (SignedColor C)) :
    (crossBlock σ a s).rankedFeatures = blockCrossings σ a 0 s := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    simp only [crossBlock, SlicedDiagram.rankedFeatures, List.length_nil, SliceEvent.crossing_word,
      SlicedDiagram.consStrand_rankedFeatures, ih, blockCrossings]
    exact congrArg (List.cons _) (by simpa only [Nat.one_add] using shift_blockCrossings σ a bs 1 0)

private def rightFeature (a : SignedColor C) (f : SliceEvent s t) :
    SlicedDiagram (s ++ [a]) (t ++ [a]) := .step [] [a] f (.vertical _)

private def leftFeature (a : SignedColor C) (f : SliceEvent s t) :
    SlicedDiagram (a :: s) (a :: t) :=
  (List.append_nil (a :: s)) ▸ (List.append_nil (a :: t)) ▸
    (.step [a] [] f (.vertical _) :
      SlicedDiagram ((a :: s) ++ []) ((a :: t) ++ []))

private theorem leftFeature_spec (mode : Bool) (a : SignedColor C) (f : SliceEvent s t) :
    (leftFeature a f).rankedFeatures = [(1, ⟨s,t,f.word⟩)] ∧
      WordEquiv mode (leftFeature a f).word ((RibbonWord.id [a]).tensor (f.word)) := by
  have transport {i j i' j' : List (SignedColor C)} (h : i = i') (k : j = j')
      (A : SlicedDiagram i j) :
      (h ▸ k ▸ A : SlicedDiagram i' j').rankedFeatures = A.rankedFeatures ∧
      (h ▸ k ▸ A : SlicedDiagram i' j').word = A.word.castBoundary h k := by
    cases h; cases k; exact ⟨rfl,rfl⟩
  obtain ⟨ranks, word⟩ := transport (List.append_nil (a :: s)) (List.append_nil (a :: t))
    (SlicedDiagram.step [a] [] f (.vertical _))
  refine ⟨ranks, ?_⟩
  unfold leftFeature
  rw [word]
  have cast {i j i' j' : List (SignedColor C)} {A B : RibbonWord i j}
      (h : i = i') (k : j = j') (e : WordEquiv mode A B) :
      WordEquiv mode (A.castBoundary h k) (B.castBoundary h k) := by cases h; cases k; exact e
  exact (cast _ _ (WordEquiv.compId _)).trans (WordEquiv.tensorUnitRight _)

variable {i j i' j' p q : List (SignedColor C)}
variable {G : ColoredRibbonSurface C i j} {H : ColoredRibbonSurface C i' j'}
variable {D : StandardProjection G} {E : StandardProjection H}

/-- Passing either end of a strand over or under a feature, with its full horizontal
and vertical context. For a minimum or maximum take the corresponding cup or cap. -/
theorem Slices.wordEquiv_of_feature_pass (S : Slices D p q) (T : Slices E p q)
    (mode : Bool) (σ : CrossingSign) (a : SignedColor C) (f : SliceEvent s t)
    (hf : f.word.CouponFree ∨ mode = true)
    (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ (a :: s)) ++ r)
    (hs : S.rankedFeatures = before ++ (blockCrossings σ a l.length s ++
      [(l.length, ⟨s,t,f.word⟩)]) ++ after)
    (ht : T.rankedFeatures = before ++ ((l.length+1, ⟨s,t,f.word⟩) ::
      blockCrossings σ a l.length t) ++ after) : WordEquiv mode S.readWord T.readWord := by
  let L := (crossBlock σ a s).stack (rightFeature a f)
  let R := (leftFeature a f).stack (crossBlock σ a t)
  obtain ⟨lr,lw⟩ := leftFeature_spec mode a f
  have rwrd : WordEquiv mode (rightFeature a f).word ((f.word).tensor (.id [a])) :=
    (WordEquiv.compId _).trans ((WordEquiv.tensorUnitLeft _).tensor (.refl _))
  have lhs := ((crossBlock σ a s).stack_word (rightFeature a f) mode).trans ((crossBlock_word σ a s mode).comp rwrd)
  have rhs := ((leftFeature a f).stack_word (crossBlock σ a t) mode).trans (lw.comp (crossBlock_word σ a t mode))
  apply S.wordEquiv_of_diagram_move T L R (lhs.trans ((WordEquiv.crossRight_naturality σ a f.word hf).trans rhs.symm))
    l r before after cut
  · simpa only [L, SlicedDiagram.stack_rankedFeatures, crossBlock_ranks, rightFeature, SlicedDiagram.rankedFeatures,
      SliceEvent.word, List.map_append, shift_blockCrossings, List.length_nil, Nat.add_zero,
      List.map_cons, List.map_nil] using hs
  · simpa only [R, SlicedDiagram.stack_rankedFeatures, crossBlock_ranks, lr, List.cons_append,
      List.nil_append, List.map_cons, shift_blockCrossings, Nat.add_zero] using ht

/-- The full words before and after a strand passes a flat coupon, for either
depth ordering and arbitrary arities, including an empty input or output block. -/
theorem Slices.wordEquiv_of_coupon_slide (S : Slices D p q) (T : Slices E p q)
    (σ : CrossingSign) (a : SignedColor C) (f : boundaryObject s ⟶ boundaryObject t)
    (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ (a :: s)) ++ r)
    (hs : S.rankedFeatures = before ++ (blockCrossings σ a l.length s ++
      [(l.length, ⟨s,t,ofGenerator (.coupon f)⟩)]) ++ after)
    (ht : T.rankedFeatures = before ++ ((l.length+1, ⟨s,t,ofGenerator (.coupon f)⟩) ::
      blockCrossings σ a l.length t) ++ after) : WordEquiv true S.readWord T.readWord :=
  S.wordEquiv_of_feature_pass T true σ a (.generator (.coupon f)) (.inr rfl) l r before after cut hs ht

end RibbonGraphs.StandardProjection

end Turaev94
