/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.SliceRanks
import Turaev94.RibbonGraphs.ProjectionProofs.LocalMoves

/-!
# Local moves and level exchanges in complete words

At the common incoming cut split the strands into the left neighbors, the
left event, the intervening strands, the right event, and the right neighbors.
Read the two possible orders in this same decomposition and apply interchange.
The horizontal rank of the right event changes by the change in arity of the
left event. The prefix and suffix of the diagram may contain arbitrary events.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private def letter {a b : List (SignedColor C)} (f : RibbonWord a b) : WordWithBoundary C := ⟨a,b,f⟩
private def tensorLetter (f g : WordWithBoundary C) : WordWithBoundary C := letter (f.2.2.tensor g.2.2)
private def units (l : List (SignedColor C)) : WordWithBoundary C := letter (RibbonWord.id l)
private def flank (l : List (SignedColor C)) (f : WordWithBoundary C) (r : List (SignedColor C)) :=
  tensorLetter (tensorLetter (units l) f) (units r)

private def Related (mode : Bool) (f g : WordWithBoundary C) : Prop :=
  ∃ (i : f.1 = g.1) (o : f.2.1 = g.2.1), WordEquiv mode (f.2.2.castBoundary i o) g.2.2

private theorem Related.of_equiv {mode : Bool} {a b : List (SignedColor C)} {f g : RibbonWord a b}
    (h : WordEquiv mode f g) : Related mode (letter f) (letter g) := ⟨rfl, rfl, h⟩

private theorem Related.refl (mode : Bool) (f : WordWithBoundary C) : Related mode f f := ⟨rfl, rfl, .refl _⟩

private theorem Related.of_eq (mode : Bool) {f g : WordWithBoundary C} (e : f = g) :
    Related mode f g := e ▸ Related.refl mode f

private theorem Related.symm {mode : Bool} {f g : WordWithBoundary C} (h : Related mode f g) :
    Related mode g f := by
  obtain ⟨a,b,f⟩ := f
  obtain ⟨a',b',g⟩ := g
  dsimp only [Related] at h
  obtain ⟨rfl, rfl, e⟩ := h
  exact .of_equiv e.symm

private theorem Related.trans {mode : Bool} {f g h : WordWithBoundary C}
    (e : Related mode f g) (d : Related mode g h) : Related mode f h := by
  obtain ⟨a,b,f⟩ := f
  obtain ⟨a',b',g⟩ := g
  obtain ⟨a'',b'',h⟩ := h
  dsimp only [Related] at e d
  obtain ⟨rfl, rfl, e⟩ := e
  obtain ⟨rfl, rfl, d⟩ := d
  exact .of_equiv (e.trans d)

private theorem Related.tensor {mode : Bool} {f f' g g' : WordWithBoundary C}
    (e : Related mode f f') (d : Related mode g g') :
    Related mode (tensorLetter f g) (tensorLetter f' g') := by
  obtain ⟨a,b,f⟩ := f
  obtain ⟨a',b',f'⟩ := f'
  obtain ⟨i,j,g⟩ := g
  obtain ⟨i',j',g'⟩ := g'
  dsimp only [Related, letter] at e d
  obtain ⟨rfl,rfl,e⟩ := e
  obtain ⟨rfl,rfl,d⟩ := d
  exact .of_equiv (e.tensor d)

private theorem Related.comp {mode : Bool} {a b c a' b' c' : List (SignedColor C)}
    {f : RibbonWord a b} {g : RibbonWord b c} {f' : RibbonWord a' b'} {g' : RibbonWord b' c'}
    (e : Related mode (letter f) (letter f')) (d : Related mode (letter g) (letter g')) :
    Related mode (letter (f.comp g)) (letter (f'.comp g')) := by
  dsimp only [Related, letter] at e d
  obtain ⟨rfl,rfl,e⟩ := e
  obtain ⟨_,rfl,d⟩ := d
  exact .of_equiv (e.comp d)

private theorem reassoc (mode : Bool) (f g h : WordWithBoundary C) :
    Related mode (tensorLetter (tensorLetter f g) h) (tensorLetter f (tensorLetter g h)) :=
  ⟨List.append_assoc .., List.append_assoc .., .tensorAssoc ..⟩

private theorem merge_right (mode : Bool) (f : WordWithBoundary C) (m r : List (SignedColor C)) :
    Related mode (tensorLetter (tensorLetter f (units m)) (units r))
      (tensorLetter f (units (m ++ r))) :=
  (reassoc mode ..).trans ((Related.refl mode f).tensor (.of_equiv (.tensorId m r)))

variable {s t s' t' : List (SignedColor C)}
variable {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C s' t'}
variable {D : StandardProjection G} {E : StandardProjection H}

private theorem neighbors (S : HorizontalSlice D) (l r : List (SignedColor C)) (f : WordWithBoundary C)
    (hbot : S.bottom = (l ++ f.1) ++ r) (hrank : S.rank = l.length) (hf : S.feature.read = f) :
    S.leftContext.colors = l ∧ S.rightContext.colors = r := by
  rw [← S.take_bottom, ← S.drop_bottom, hbot, hrank, hf, ← List.length_append, List.drop_left,
    List.append_assoc, List.take_left]
  exact ⟨rfl, rfl⟩

private theorem slice_as (S : HorizontalSlice D) (l r : List (SignedColor C)) (f : WordWithBoundary C)
    (hbot : S.bottom = (l ++ f.1) ++ r) (hrank : S.rank = l.length) (hf : S.feature.read = f) :
    letter S.word = flank l f r := by
  obtain ⟨hl,hr⟩ := neighbors S l r f hbot hrank hf
  change flank S.leftContext.colors S.feature.read S.rightContext.colors = _
  rw [hl, hr, hf]

private theorem exchange_pair {mode : Bool} (S U : HorizontalSlice D) (T V : HorizontalSlice E)
    (l m r : List (SignedColor C)) (f g : WordWithBoundary C)
    (hf : letter S.word = flank l f (m ++ (g.1 ++ r)))
    (hg : letter U.word = flank ((l ++ f.2.1) ++ m) g r)
    (jg : letter T.word = flank ((l ++ f.1) ++ m) g r)
    (jf : letter V.word = flank l f (m ++ (g.2.1 ++ r)))
    (mid : S.top = U.bottom) (mid' : T.top = V.bottom) :
    Related mode (letter ((S.word.castBoundary rfl mid).comp U.word))
      (letter ((T.word.castBoundary rfl mid').comp V.word)) := by
  let F := flank l f m
  let Q := tensorLetter g (units r)
  have oneSide (v : List (SignedColor C)) : Related mode (flank l f (m ++ v))
      (tensorLetter F (units v)) := (merge_right mode (tensorLetter (units l) f) m v).symm
  have otherSide (u : List (SignedColor C)) : Related mode (flank u g r) (tensorLetter (units u) Q) :=
    reassoc mode (units u) g (units r)
  have cast_letter {a b b' : List (SignedColor C)} (w : RibbonWord a b) (he : b = b') :
      letter (w.castBoundary rfl he) = letter w := by subst b'; rfl
  have e₁ : Related mode (letter (S.word.castBoundary rfl mid)) (letter (F.2.2.tensor (.id Q.1))) := by
    rw [cast_letter, hf]
    exact oneSide _
  have e₂ : Related mode (letter U.word) (letter ((RibbonWord.id F.2.1).tensor Q.2.2)) := by
    rw [hg]
    exact otherSide _
  have d₁ : Related mode (letter (T.word.castBoundary rfl mid')) (letter ((RibbonWord.id F.1).tensor Q.2.2)) := by
    rw [cast_letter, jg]
    exact otherSide _
  have d₂ : Related mode (letter V.word) (letter (F.2.2.tensor (.id Q.2.1))) := by
    rw [jf]
    exact oneSide _
  exact (e₁.comp e₂).trans ((Related.of_equiv (WordEquiv.exchange_levels F.2.2 Q.2.2)).trans
    (d₁.comp d₂).symm)

private theorem between_blocks {α : Type*} {a b c d : List α} {n : ℕ}
    (split : a ++ b = c ++ d) (len : c.length = a.length + n) :
    ∃ m, m.length = n ∧ c = a ++ m ∧ b = m ++ d := by
  rcases List.append_eq_append_iff.mp split with ⟨m, hc, hb⟩ | ⟨m, ha, hd⟩
  · refine ⟨m, ?_, hc, hb⟩
    rw [hc, List.length_append] at len
    omega
  · rw [ha, List.length_append] at len
    obtain rfl : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simp_all, by simpa using ha.symm, by simpa using hd.symm⟩

private theorem exchange_of_ranks {mode : Bool} (S U : HorizontalSlice D) (T V : HorizontalSlice E)
    (mid : S.top = U.bottom) (mid' : T.top = V.bottom) (bot : S.bottom = T.bottom)
    (k n : ℕ) (f g : WordWithBoundary C)
    (s₁ : (S.rank, S.feature.read) = (k, f))
    (s₂ : (U.rank, U.feature.read) = (k + f.2.1.length + n, g))
    (t₁ : (T.rank, T.feature.read) = (k + f.1.length + n, g))
    (t₂ : (V.rank, V.feature.read) = (k, f)) :
    Related mode (letter ((S.word.castBoundary rfl mid).comp U.word))
      (letter ((T.word.castBoundary rfl mid').comp V.word)) := by
  obtain ⟨sk, sf⟩ := Prod.mk.inj s₁
  obtain ⟨uk, ug⟩ := Prod.mk.inj s₂
  obtain ⟨tk, tg⟩ := Prod.mk.inj t₁
  obtain ⟨vk, vf⟩ := Prod.mk.inj t₂
  let l := S.leftContext.colors
  let r := T.rightContext.colors
  have lk : l.length = k := S.left_length.trans sk
  have cuts : (l ++ f.1) ++ S.rightContext.colors = T.leftContext.colors ++ (g.1 ++ r) := by
    simpa only [HorizontalSlice.bottom, sf, tg, List.append_assoc, l, r] using bot
  obtain ⟨m, mk, left, right⟩ := between_blocks (n := n) cuts
    (by rw [T.left_length, tk, List.length_append, lk])
  have Sread : letter S.word = flank l f (m ++ (g.1 ++ r)) := by
    change flank l S.feature.read S.rightContext.colors = _
    rw [sf, right]
  have Tread : letter T.word = flank ((l ++ f.1) ++ m) g r := by
    change flank T.leftContext.colors T.feature.read r = _
    rw [tg, left]
  have uBot : U.bottom = (((l ++ f.2.1) ++ m) ++ g.1) ++ r := by
    rw [← mid, HorizontalSlice.top, sf, right]
    simp only [l, List.append_assoc]
  have vBot : V.bottom = (l ++ f.1) ++ (m ++ (g.2.1 ++ r)) := by
    rw [← mid', HorizontalSlice.top, tg, left]
    simp only [r, List.append_assoc]
  exact exchange_pair S U T V l m r f g Sread
    (slice_as U _ _ g uBot (by rw [uk, List.length_append, List.length_append, lk, mk]) ug) Tread
    (slice_as V l _ f vBot (vk.trans lk.symm) vf) mid mid'

private theorem uncons {a b} (W : Slices D a b) {x xs} (hw : W.rankedFeatures = x :: xs) :
    ∃ (S : HorizontalSlice D) (tail : Slices D S.top b),
      a = S.bottom ∧ (S.rank, S.feature.read) = x ∧ tail.rankedFeatures = xs ∧
      letter W.readWord = letter (S.word.comp tail.readWord) := by
  cases W with
  | vertical => cases hw
  | step S tail =>
    obtain ⟨hf, ht⟩ := List.cons.inj hw
    exact ⟨S, tail, rfl, hf, ht, rfl⟩

private theorem uncons_two (mode : Bool) {a b} (W : Slices D a b) {x y xs}
    (hw : W.rankedFeatures = x :: y :: xs) :
    ∃ (S U : HorizontalSlice D) (tail : Slices D U.top b) (mid : S.top = U.bottom),
      a = S.bottom ∧ (S.rank, S.feature.read) = x ∧ (U.rank, U.feature.read) = y ∧
      tail.rankedFeatures = xs ∧ Related mode (letter W.readWord)
        (letter (((S.word.castBoundary rfl mid).comp U.word).comp tail.readWord)) := by
  obtain ⟨S, rest, start, hx, hr, e⟩ := uncons W hw
  obtain ⟨U, tail, mid, hy, ht, d⟩ := uncons rest hr
  have cast_same {i j j' : List (SignedColor C)} (w : RibbonWord i j) (h : j = j') :
      Related mode (letter w) (letter (w.castBoundary rfl h)) := by
    subst j'
    exact .refl ..
  have htail : Related mode (letter rest.readWord) (letter (U.word.comp tail.readWord)) := d ▸ .refl ..
  refine ⟨S, U, tail, mid, start, hx, hy, ht, ?_⟩
  rw [e]
  exact ((cast_same S.word mid).comp htail).trans (.of_equiv (WordEquiv.assoc ..).symm)

private theorem exchange_in_list (mode : Bool) (k n : ℕ) (f g : WordWithBoundary C)
    (before after : List (ℕ × WordWithBoundary C)) :
    ∀ {a b a'} (S : Slices D a b) (T : Slices E a' b), a = a' →
      S.rankedFeatures = before ++ (k,f) :: (k + f.2.1.length + n,g) :: after →
      T.rankedFeatures = before ++ (k + f.1.length + n,g) :: (k,f) :: after →
      Related mode (letter S.readWord) (letter T.readWord) := by
  induction before with
  | nil =>
    intro a b a' S T bot hs ht
    obtain ⟨L,U,tail,mid,lo,s₁,s₂,r₁,eq₁⟩ := uncons_two mode S hs
    obtain ⟨M,V,rest,mid',lo',t₁,t₂,r₂,eq₂⟩ := uncons_two mode T ht
    have pair := exchange_of_ranks (mode := mode) L U M V mid mid' (lo.symm.trans (bot.trans lo'))
      k n f g s₁ s₂ t₁ t₂
    have top : U.top = V.top := pair.choose_spec.choose
    have same := tail.wordWithBoundary_eq_of_rankedFeatures_eq rest top (r₁.trans r₂.symm)
    have tailRel : Related mode (letter tail.readWord) (letter rest.readWord) := Related.of_eq mode same
    exact eq₁.trans ((pair.comp tailRel).trans eq₂.symm)
  | cons x xs ih =>
    intro a b a' S T bot hs ht
    obtain ⟨L,tail,lo,h₁,r₁,eq₁⟩ := uncons S hs
    obtain ⟨M,rest,lo',h₂,r₂,eq₂⟩ := uncons T ht
    have h := h₁.trans h₂.symm
    have eq := L.wordWithBoundary_eq_of_rank_eq M (lo.symm.trans (bot.trans lo'))
      (congrArg Prod.fst h) (congrArg Prod.snd h)
    have step : Related mode (letter L.word) (letter M.word) := Related.of_eq mode eq
    have top := congrArg (fun v : WordWithBoundary C ↦ v.2.1) eq
    rw [eq₁, eq₂]
    exact step.comp (ih tail rest top r₁ r₂)

/-- The full read words on the two sides of a vertical level exchange, with `k` strands
on the far left and `n` strands between the two events. All other events can occur in
the common prefix and suffix, and the number of strands on the far right is arbitrary. -/
theorem Slices.wordEquiv_of_exchange_levels {a b} (S : Slices D a b) (T : Slices E a b)
    (mode : Bool) (k n : ℕ) (f g : WordWithBoundary C) (before after : List (ℕ × WordWithBoundary C))
    (hs : S.rankedFeatures = before ++ (k,f) :: (k + f.2.1.length + n,g) :: after)
    (ht : T.rankedFeatures = before ++ (k + f.1.length + n,g) :: (k,f) :: after) :
    WordEquiv mode S.readWord T.readWord := by
  obtain ⟨_, _, h⟩ := exchange_in_list mode k n f g before after S T rfl hs ht
  exact h

/-- Boundary reached after the indicated number of events, or the terminal boundary
if the slicing has fewer events. -/
noncomputable def Slices.boundaryAfter {a b} (S : Slices D a b) (n : ℕ) : List (SignedColor C) :=
  match S, n with
  | .vertical a, _ => a
  | .step L _, 0 => L.bottom
  | .step _ rest, n+1 => rest.boundaryAfter n

private theorem split_features {a b} (S : Slices D a b) (front back : List (ℕ × WordWithBoundary C))
    (h : S.rankedFeatures = front ++ back) (mode : Bool) :
    ∃ (c : List (SignedColor C)) (L : Slices D a c) (R : Slices D c b),
      L.rankedFeatures = front ∧ R.rankedFeatures = back ∧
      WordEquiv mode S.readWord (L.readWord.comp R.readWord) := by
  induction front generalizing a with
  | nil => exact ⟨a, .vertical a, S, rfl, h, (WordEquiv.idComp _).symm⟩
  | cons x xs ih =>
    cases S with
    | vertical => cases h
    | step L rest =>
      obtain ⟨hx, hr⟩ := List.cons.inj h
      obtain ⟨c, pre, suf, hl, hs, he⟩ := ih rest hr
      exact ⟨c, .step L pre, suf, congrArg₂ List.cons hx hl, hs,
        ((WordEquiv.refl L.word).comp he).trans (WordEquiv.assoc ..).symm⟩

private theorem nest_flank (mode : Bool) (l u v r : List (SignedColor C)) (f : WordWithBoundary C) :
    Related mode (flank l (flank u f v) r) (flank (l ++ u) f (v ++ r)) := by
  let e₁ := (reassoc mode (units l) (tensorLetter (units u) f) (units v)).symm
  let e₂ := ((reassoc mode (units l) (units u) f).symm.trans
    ((Related.of_equiv (WordEquiv.tensorId l u)).tensor (Related.refl mode f))).tensor (Related.refl mode (units v))
  exact ((e₁.trans e₂).tensor (Related.refl mode (units r))).trans (merge_right mode ..)

variable {i j : List (SignedColor C)} {G₁ G₂ : ColoredRibbonSurface C i j}
variable {P : StandardProjection G₁} {Q : StandardProjection G₂}

private theorem replace_block (mode : Bool) {u v : List (SignedColor C)}
    {f g : RibbonWord u v} (hmove : WordEquiv mode f g) (l r : List (SignedColor C))
    (lhs rhs before after : List (ℕ × WordWithBoundary C))
    (left : ∀ {a b} (A : Slices D a b), a = (l ++ u) ++ r → A.rankedFeatures = lhs →
      Related mode (letter A.readWord) (flank l (letter f) r))
    (right : ∀ {a b} (A : Slices E a b), a = (l ++ u) ++ r → A.rankedFeatures = rhs →
      Related mode (letter A.readWord) (flank l (letter g) r)) :
    ∀ {a b a'} (S : Slices D a b) (T : Slices E a' b), a = a' →
      S.boundaryAfter before.length = (l ++ u) ++ r →
      S.rankedFeatures = before ++ lhs ++ after →
      T.rankedFeatures = before ++ rhs ++ after →
      Related mode (letter S.readWord) (letter T.readWord) := by
  induction before with
  | nil =>
    intro a b a' S T bot cut hs ht
    have atZero {a b} (V : Slices D a b) : V.boundaryAfter 0 = a := by cases V <;> rfl
    rw [List.length_nil, atZero] at cut
    obtain ⟨_, A, B, ha, hb, hS⟩ := split_features S _ _ hs mode
    obtain ⟨_, F, K, hf, hk, hT⟩ := split_features T _ _ ht mode
    have e₁ := left A cut ha
    have e₂ := right F (bot.symm.trans cut) hf
    have core := (e₁.trans (Related.of_equiv (hmove.in_context l r))).trans e₂.symm
    have eq := B.wordWithBoundary_eq_of_rankedFeatures_eq K core.choose_spec.choose (hb.trans hk.symm)
    exact (Related.of_equiv hS).trans ((core.comp (Related.of_eq mode eq)).trans (.of_equiv hT.symm))
  | cons x xs ih =>
    intro a b a' S T bot cut hs ht
    cases S with
    | vertical => cases hs
    | step F B =>
      cases T with
      | vertical => cases ht
      | step L K =>
        obtain ⟨f, hb⟩ := List.cons.inj hs
        obtain ⟨g, hk⟩ := List.cons.inj ht
        have e := f.trans g.symm
        have eq := F.wordWithBoundary_eq_of_rank_eq L bot (congrArg Prod.fst e) (congrArg Prod.snd e)
        exact (Related.of_eq mode eq).comp
          (ih B K (congrArg (fun p : WordWithBoundary C ↦ p.2.1) eq) cut hb hk)

private theorem padded_diagram (mode : Bool) {a b : List (SignedColor C)}
    (M : SlicedDiagram a b) (l r : List (SignedColor C)) :
    ∀ {a' b'} (S : Slices D a' b'), a' = (l ++ a) ++ r →
      S.rankedFeatures = M.rankedFeatures.map (fun p ↦ (l.length + p.1, p.2)) →
      Related mode (letter S.readWord) (flank l (letter M.word) r) := by
  induction M with
  | vertical a =>
    intro a' b' S bot hs
    cases S with
    | step => cases hs
    | vertical =>
      subst a'
      exact (((Related.of_equiv (WordEquiv.tensorId l a)).tensor (Related.refl mode (units r))).trans
        (.of_equiv (WordEquiv.tensorId (l ++ a) r))).symm
  | step u v f rest ih =>
    intro a' b' S bot hs
    cases S with
    | vertical => cases hs
    | step T tail =>
      obtain ⟨h, htail⟩ := List.cons.inj hs
      have eq := slice_as T (l ++ u) (v ++ r) (letter f.word)
        (by simpa only [letter, List.append_assoc] using bot)
        (by simpa only [List.length_append] using congrArg Prod.fst h) (congrArg Prod.snd h)
      have e : Related mode (letter T.word) (flank l (flank u (letter f.word) v) r) :=
        eq ▸ (nest_flank mode l u v r (letter f.word)).symm
      exact (e.comp (ih tail e.choose_spec.choose htail)).trans (.of_equiv (WordEquiv.comp_in_context ..))

/-- Read a change of model diagrams inside actual geometric slices, allowing arbitrary
surrounding horizontal strands and arbitrary common events before and after the move. -/
theorem Slices.wordEquiv_of_diagram_move {a b u v} (S : Slices D a b) (T : Slices E a b)
    (L R : SlicedDiagram u v) {mode : Bool} (move : WordEquiv mode L.word R.word)
    (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ u) ++ r)
    (hs : S.rankedFeatures = before ++ (L.rankedFeatures.map (fun p ↦ (l.length + p.1,p.2))) ++ after)
    (ht : T.rankedFeatures = before ++ (R.rankedFeatures.map (fun p ↦ (l.length + p.1,p.2))) ++ after) :
    WordEquiv mode S.readWord T.readWord := by
  obtain ⟨_, _, h⟩ := replace_block mode move l r _ _ before after
    (padded_diagram mode L l r) (padded_diagram mode R l r) S T rfl cut hs ht
  exact h

/-- Insert a local geometric word equivalence into two longer slicings. The same
events can precede or follow the move. Each event in the local model has its
rank shifted by the number of strands in the fixed left context. -/
theorem Slices.wordEquiv_of_local_move {a b u v} (S : Slices D a b) (T : Slices E a b)
    (L : Slices P u v) (R : Slices Q u v) {mode : Bool} (move : WordEquiv mode L.readWord R.readWord)
    (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
    (cut : S.boundaryAfter before.length = (l ++ u) ++ r)
    (hs : S.rankedFeatures = before ++ (L.rankedFeatures.map (fun p ↦ (l.length + p.1,p.2))) ++ after)
    (ht : T.rankedFeatures = before ++ (R.rankedFeatures.map (fun p ↦ (l.length + p.1,p.2))) ++ after) :
    WordEquiv mode S.readWord T.readWord := by
  obtain ⟨A, ra, wa⟩ := L.exists_slicedDiagram
  obtain ⟨B, rb, wb⟩ := R.exists_slicedDiagram
  exact S.wordEquiv_of_diagram_move T A B (wa.symm ▸ wb.symm ▸ move) l r before after cut
    (by rwa [ra]) (by rwa [rb])

end Turaev94.RibbonGraphs.StandardProjection
