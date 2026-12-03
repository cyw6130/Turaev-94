/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations

/-!
# Reading single curls on a downward strand

The positive curl closes a mixed crossing with an opposite cap. The negative curl
opens one with an opposite cup. Expanding these bends by I.(2.5.d–e) exposes one
twist. Moving it along the downward strand leaves an inverse mixed crossing pair
and a snake, which cancel by I.(3.2.g) and I.(3.2.b).
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {a b c d e f : List (SignedColor C)}

/-- The three local features of a blackboard curl, ordered from bottom to top. -/
def curl : (sign : CrossingSign) → (V : C) → RibbonWord [down V] [down V]
  | .pos, V =>
    ((cup V).tensor (.id [down V])).comp <|
      ((id [down V]).tensor (y .pos V V)).comp ((id [down V]).tensor (capNeg V))
  | .neg, V =>
    ((cupNeg V).tensor (.id [down V])).comp <|
      ((y .neg V V).tensor (.id [down V])).comp ((id [down V]).tensor (cap V))

/-- The curl whose crossing has two downward branches. Its other branch points upward
at that level, to the left of the crossing. -/
def downwardCurl (s : CrossingSign) (V : C) : RibbonWord [down V] [down V] :=
  ((cupNeg V).tensor (.id [down V])).comp <|
    ((id [up V]).tensor (xCross s V V)).comp ((cap V).tensor (.id [down V]))

private def wordSetoid (a b : List (SignedColor C)) : Setoid (RibbonWord a b) where
  r := WordEquiv false
  iseqv := ⟨WordEquiv.refl, WordEquiv.symm, WordEquiv.trans⟩

private abbrev Q (a b : List (SignedColor C)) := Quotient (wordSetoid a b)

private def cl (v : RibbonWord a b) : Q a b := Quotient.mk _ v

private def seq (u : Q a b) (v : Q b c) : Q a c :=
  Quotient.map₂ comp (fun _ _ hu _ _ hv ↦ WordEquiv.comp hu hv) u v

@[elab_without_expected_type] private def par (u : Q a b) (v : Q c d) : Q (a ++ c) (b ++ d) :=
  Quotient.map₂ tensor (fun _ _ hu _ _ hv ↦ WordEquiv.tensor hu hv) u v

private def one (a : List (SignedColor C)) := cl (id a)


private theorem seq_assoc (u : Q a b) (v : Q b c) (w : Q c d) :
    (seq (seq u v) w) = (seq u (seq v w)) := by
  induction u using Quotient.inductionOn with | _ u =>
    induction v using Quotient.inductionOn with | _ v =>
      induction w using Quotient.inductionOn with | _ w =>
        exact Quotient.sound (.assoc u v w : WordEquiv false _ _)

private theorem one_seq (u : Q a b) : (seq (one a) u) = u := by
  induction u using Quotient.inductionOn with | _ u =>
    exact Quotient.sound (.idComp u : WordEquiv false _ _)

private theorem seq_one (u : Q a b) : (seq u (one b)) = u := by
  induction u using Quotient.inductionOn with | _ u =>
    exact Quotient.sound (.compId u : WordEquiv false _ _)

private theorem par_seq (u : Q a b) (v : Q b c) (w : Q d e) (x : Q e f) :
    (par (seq u v) (seq w x)) = (seq (par u w) (par v x)) := by
  induction u using Quotient.inductionOn with | _ u =>
    induction v using Quotient.inductionOn with | _ v =>
      induction w using Quotient.inductionOn with | _ w =>
        induction x using Quotient.inductionOn with | _ x =>
          exact Quotient.sound (.interchange u v w x : WordEquiv false _ _)

private theorem par_one (a b : List (SignedColor C)) :
    (par (one a) (one b)) = one (a ++ b) :=
  Quotient.sound (.tensorId a b : WordEquiv false _ _)

private theorem left_seq (a : List (SignedColor C)) (v : Q b c) (w : Q c d) :
    (par (one a) (seq v w)) = (seq (par (one a) v) (par (one a) w)) := by
  simpa only [seq_one] using par_seq (one a) (one a) v w

private theorem right_seq (u : Q a b) (v : Q b c) (d : List (SignedColor C)) :
    (par (seq u v) (one d)) = (seq (par u (one d)) (par v (one d))) := by
  simpa only [seq_one] using par_seq u v (one d) (one d)

private theorem par_exchange (u : Q a b) (v : Q c d) :
    (seq (par u (one c)) (par (one b) v)) = (seq (par (one a) v) (par u (one d))) := by
  simp only [← par_seq, seq_one, one_seq]

private theorem right_cancel_pair {u : Q a b} {v : Q b a} (h : (seq u v) = one a)
    (w : Q a c) : (seq u (seq v w)) = w := by rw [← seq_assoc, h, one_seq]

private theorem move_across_inverse {u : Q a b} {v : Q b a}
    (hu : (seq u v) = one a) (hv : (seq v u) = one b)
    {j : Q a a} {k : Q b b} (h : (seq j u) = (seq u k)) :
    (seq k v) = (seq v j) := by
  calc
    _ = (seq v (seq u (seq k v))) := (right_cancel_pair hv _).symm
    _ = (seq v (seq (seq j u) v)) := by rw [h, seq_assoc]
    _ = _ := by rw [seq_assoc j, hu, seq_one]

private theorem nil_par (u : Q a b) : (par (one []) u) = u := by
  induction u using Quotient.inductionOn with | _ u =>
    exact Quotient.sound (.tensorUnitLeft u : WordEquiv false _ _)

private theorem par_nil_pair {A B D E : SignedColor C} (u : Q [A,B] [D,E]) :
    (par u (one [])) = u := by
  induction u using Quotient.inductionOn with | _ u =>
    exact Quotient.sound (.tensorUnitRight u : WordEquiv false _ _)

private theorem single_par_assoc {A B : SignedColor C} (u : Q [A] [B]) (v : Q c d) (w : Q e f) :
    (par (par u v) w) = (par u (par v w)) := by
  induction u using Quotient.inductionOn with | _ u =>
    induction v using Quotient.inductionOn with | _ v =>
      induction w using Quotient.inductionOn with | _ w =>
        exact Quotient.sound (.tensorAssoc u v w : WordEquiv false _ _)

private def Commutes (u : Q a b) (i : Q a a) (j : Q b b) : Prop := (seq i u) = (seq u j)

private theorem Commutes.seq {u : Q a b} {v : Q b c} {i : Q a a} {j : Q b b} {k : Q c c}
    (hu : Commutes u i j) (hv : Commutes v j k) : Commutes (seq u v) i k := by
  unfold Commutes at *
  rw [← seq_assoc, hu, seq_assoc, hv, seq_assoc]

private theorem Commutes.par {u : Q a b} {v : Q c d} {i : Q a a} {j : Q b b}
    {k : Q c c} {l : Q d d} (hu : Commutes u i j) (hv : Commutes v k l) :
    Commutes (par u v) (par i k) (par j l) := by
  unfold Commutes at *
  rw [← par_seq, ← par_seq, hu, hv]

private theorem commutes_one (u : Q a b) : Commutes u (one a) (one b) := (one_seq u).trans (seq_one u).symm

private theorem one_commutes (i : Q a a) : Commutes (one a) i i := (seq_one i).trans (one_seq i).symm

private theorem x_commutes_twist (s : CrossingSign) (V : C) :
    Commutes (cl (xCross s V V)) (par (cl (twist .pos V)) (one [down V]))
      (par (one [down V]) (cl (twist .pos V))) := by
  have slide : (seq (par (one [down V]) (cl (twist .pos V))) (cl (xCross s.reverse V V))) =
      (seq (cl (xCross s.reverse V V)) (par (cl (twist .pos V)) (one [down V]))) :=
    Quotient.sound (.tangle (.slideTwist s.reverse V V) : WordEquiv false _ _)
  have cancel (t : CrossingSign) : (seq (cl (xCross t V V)) (cl (xCross t.reverse V V))) =
      one [down V,down V] := by
    cases t
    · exact Quotient.sound (.tangle (.crossPosNeg V V) : WordEquiv false _ _)
    · exact Quotient.sound (.tangle (.crossNegPos V V) : WordEquiv false _ _)
  cases s <;> exact move_across_inverse (cancel _) (cancel _) slide

private theorem y_commutes_twist (s : CrossingSign) (V : C) :
    Commutes (cl (y s V V)) (par (one [up V]) (cl (twist .pos V)))
      (par (cl (twist .pos V)) (one [up V])) := by
  let U := one [up V]
  let D := one [down V]
  let j := cl (twist .pos V)
  have lo := (one_commutes (par U j)).par (commutes_one (cl (cup V)))
  have mid := ((commutes_one U).par (x_commutes_twist s V)).par (commutes_one U)
  have hi := (commutes_one (cl (cap V))).par (one_commutes (par j U))
  rw [par_nil_pair] at lo
  rw [nil_par] at hi
  have hm₀ : (par (par U j) (one [down V,up V])) = (par (par U (par j D)) U) := by
    rw [show one [down V,up V] = (par D U) from (par_one [down V] [up V]).symm]
    simp only [single_par_assoc, U, D]
  have hm₁ : (par (par U (par D j)) U) = (par (one [up V,down V]) (par j U)) := by
    rw [show one [up V,down V] = (par U D) from (par_one [up V] [down V]).symm]
    simp only [single_par_assoc, U, D]
  rw [hm₀] at lo
  rw [← hm₁] at hi
  exact lo.seq (mid.seq hi)

private theorem commutes_inverse {u : Q a b} {i i' : Q a a} {j j' : Q b b}
    (hu : Commutes u i j) (hi : (seq i' i) = one a) (hj : (seq j j') = one b) :
    Commutes u i' j' := by
  unfold Commutes at *
  calc
    _ = (seq i' (seq u (seq j j'))) := by rw [hj, seq_one]
    _ = (seq i' (seq (seq i u) j')) := by rw [hu, seq_assoc]
    _ = _ := by rw [seq_assoc i, right_cancel_pair hi]

private theorem y_commutes_inverse_twist (V : C) :
    Commutes (cl (y .neg V V)) (par (one [up V]) (cl (twist .neg V)))
      (par (cl (twist .neg V)) (one [up V])) := by
  apply commutes_inverse (y_commutes_twist .neg V)
  · rw [← left_seq, show (seq (cl (twist .neg V)) (cl (twist .pos V))) = one [down V] from
      Quotient.sound (.tangle (.twistNegPos V) : WordEquiv false _ _), par_one]
    rfl
  · rw [← right_seq, show (seq (cl (twist .pos V)) (cl (twist .neg V))) = one [down V] from
      Quotient.sound (.tangle (.twistPosNeg V) : WordEquiv false _ _), par_one]
    rfl

private theorem curl_pos_eq (V : C) : cl (curl .pos V) = cl (twist .pos V) := by
  let D := one [down V]
  let U := one [up V]
  let j := cl (twist .pos V)
  let c := cl (cup V)
  let e := cl (cap V)
  let y' := cl (y .pos V V)
  let z := cl (zCross .neg V V)
  have slide : (seq (par U j) y') = (seq y' (par j U)) := y_commutes_twist .pos V
  have mixed : (seq y' z) = one [up V,down V] :=
    Quotient.sound (.tangle (.mixedRight .neg V V) : WordEquiv false _ _)
  have snake : (seq (par c D) (par D e)) = D :=
    Quotient.sound (.tangle (.snakeDown V) : WordEquiv false _ _)
  have slideCup : (seq (par c D) (par D (par U j))) = (seq j (par c D)) := by
    rw [← single_par_assoc, show (par D U) = one [down V,up V] from par_one [down V] [up V]]
    exact (par_exchange c j).trans (by rw [nil_par])
  change (seq (par c D) (seq (par D y') (par D (seq (par j U) (seq z e))))) = j
  rw [← left_seq, ← seq_assoc y', ← slide, seq_assoc, right_cancel_pair mixed,
    left_seq, ← seq_assoc (par c D), slideCup, seq_assoc, snake, seq_one]

private theorem curl_neg_eq (V : C) : cl (curl .neg V) = cl (twist .neg V) := by
  let D := one [down V]
  let U := one [up V]
  let j := cl (twist .neg V)
  let c := cl (cup V)
  let e := cl (cap V)
  let y' := cl (y .neg V V)
  let z := cl (zCross .pos V V)
  have slide : (seq (par U j) y') = (seq y' (par j U)) := y_commutes_inverse_twist V
  have mixed : (seq z y') = one [down V,up V] :=
    Quotient.sound (.tangle (.mixedLeft .pos V V) : WordEquiv false _ _)
  have snake : (seq (par c D) (par D e)) = D :=
    Quotient.sound (.tangle (.snakeDown V) : WordEquiv false _ _)
  have slideCap : (seq (par (par j U) D) (par D e)) = (seq (par D e) j) := by
    rw [single_par_assoc, show (par U D) = one [up V,down V] from par_one [up V] [down V]]
    exact (par_exchange j e).trans (by
      have unit : (par j (one [])) = j := Quotient.sound (.tensorUnitRight (twist .neg V) :
        WordEquiv false _ _)
      rw [unit])
  change (seq (par (seq c (seq z (par U j))) D) (seq (par y' D) (par D e))) = j
  rw [← seq_assoc, ← right_seq, seq_assoc, seq_assoc, slide, right_cancel_pair mixed,
    right_seq, seq_assoc, slideCap, ← seq_assoc, snake]
  exact one_seq j

/-- Both single curls read the indicated twist using only the coupon-free relations. -/
theorem curl_equiv_twist (s : CrossingSign) (V : C) :
    WordEquiv false (curl s V) (twist s V) := by
  change (wordSetoid _ _).r _ _
  apply Quotient.exact
  cases s
  · exact curl_pos_eq V
  · exact curl_neg_eq V

/-- Evaluating the bent strand of a mixed crossing recovers the downward crossing. -/
private theorem y_cap (s : CrossingSign) (V : C) :
    let D := one [down V]
    let U := one [up V]
    let e := cl (cap V)
    (seq (par (cl (y s V V)) D) (par D e)) =
      (seq (par U (cl (xCross s V V))) (par e D)) := by
  let D := one [down V]
  let U := one [up V]
  let A := one [up V,down V]
  let X := cl (xCross s V V)
  let c := cl (cup V)
  let e := cl (cap V)
  let m := (par U X)
  have idDU : one [down V,up V] = (par D U) := (par_one [down V] [up V]).symm
  have idUD : one [up V,down V] = (par U D) := (par_one [up V] [down V]).symm
  have snake : (seq (par c D) (par D e)) = D :=
    Quotient.sound (.tangle (.snakeDown V) : WordEquiv false _ _)
  have lo : (par (par A c) D) = (par A (par c D)) := by
    dsimp only [A]
    rw [idUD]
    simp only [single_par_assoc]
  have hi : (seq (par (par e (one [down V,up V])) D) (par D e)) =
      (seq (par (one [up V,down V,down V]) e) (par e D)) := by
    have group (v : Q [up V,down V] []) :
        (par (par v (one [down V,up V])) D) = (par (par v D) A) := by
      induction v using Quotient.inductionOn with | _ v =>
        have h {a b v t : List (SignedColor C)} (w : RibbonWord [up V,down V] []) (h : Q a b) (k : Q v t) :
            (par (par (cl w) h) k) = (par (cl w) (par h k)) := by
          induction h using Quotient.inductionOn with | _ h =>
            induction k using Quotient.inductionOn with | _ k =>
              exact Quotient.sound (.tensorAssoc w h k : WordEquiv false _ _)
        change (par (par (cl v) (one [down V,up V])) D) = (par (par (cl v) D) A)
        rw [idDU,h,h,single_par_assoc,show (par U D) = A from idUD.symm]
    rw [group]
    have unit : (par (par e D) (one [])) = (par e D) :=
      Quotient.sound (.tensorUnitRight ((cap V).tensor (id [down V])) : WordEquiv false _ _)
    exact (par_exchange (par e D) e).trans (by rw [unit]; rfl)
  have mid : (par (par m U) D) = (par m A) := by
    dsimp only [m]
    rw [single_par_assoc,single_par_assoc,single_par_assoc]
    have h : (par (par X U) D) = (par X A) := by
      rw [← show (par U D) = A from idUD.symm]
      exact Quotient.sound (.tensorAssoc (xCross s V V) (id [up V]) (id [down V]) :
        WordEquiv false _ _)
    rw [h]
  have cross : (seq (par m A) (par (one [up V,down V,down V]) e)) =
      (seq (par (one [up V,down V,down V]) e) m) :=
    (par_exchange m e).trans (by
      have h : (par m (one [])) = m := Quotient.sound
        (.tensorUnitRight ((id [up V]).tensor (xCross s V V)) : WordEquiv false _ _)
      rw [h]
      rfl)
  have top : (par (one [up V,down V,down V]) e) = (par A (par D e)) := by
    rw [show one [up V,down V,down V] = (par A D) from (par_one [up V,down V] [down V]).symm]
    exact Quotient.sound (.tensorAssoc (id [up V,down V]) (id [down V]) (cap V) : WordEquiv false _ _)
  change (seq (par (seq (par A c) (seq (par m U) (par e (one [down V,up V])))) D) _) = _
  rw [right_seq,right_seq,seq_assoc,seq_assoc,lo,hi,mid,← seq_assoc (par m A),cross,seq_assoc,
    top,← seq_assoc (par A (par c D)),← left_seq,snake]
  dsimp only [D]
  erw [par_one [up V,down V] [down V], one_seq]

/-- In the orientation with two downward crossing branches the reading is again the
single twist. The positive computation cancels one inverse twist from I.(3.2.h). -/
theorem downwardCurl_equiv_twist (s : CrossingSign) (V : C) :
    WordEquiv false (downwardCurl s V) (twist s V) := by
  change (wordSetoid _ _).r _ _
  apply Quotient.exact
  cases s with
  | neg =>
    have h := y_cap .neg V
    exact (congrArg (seq (par (cl (cupNeg V)) (one [down V]))) h.symm).trans (curl_neg_eq V)
  | pos =>
    let U := one [up V]
    let D := one [down V]
    let j := cl (twist .neg V)
    let i := cl (twist .pos V)
    let e := cl (cap V)
    let c := cl (cup V)
    let z := cl (zCross .pos V V)
    let X := cl (xCross .pos V V)
    have slide := commutes_inverse (x_commutes_twist .pos V)
      (i' := (par j D)) (j' := (par D j))
    have cancel : (seq j i) = D := Quotient.sound (.tangle (.twistNegPos V) : WordEquiv false _ _)
    have cancel' : (seq i j) = D := Quotient.sound (.tangle (.twistPosNeg V) : WordEquiv false _ _)
    have h : Commutes X (par j D) (par D j) := slide
      (by rw [← right_seq,cancel,par_one]) (by rw [← left_seq,cancel',par_one])
    have lift := (commutes_one U).par h
    have h₀ : (par (par U j) D) = (par U (par j D)) := single_par_assoc ..
    have h₁ : (par U (par D j)) = (par (one [up V,down V]) j) := by
      rw [← single_par_assoc,show (par U D) = one [up V,down V] from par_one [up V] [down V]]
    have pull : (seq (par (par U j) D) (seq (par U X) (par e D))) =
        (seq (par U X) (seq (par e D) j)) := by
      change (seq (par U (par j D)) _) = _ at lift
      rw [h₀, ← seq_assoc,lift,seq_assoc,h₁,← par_exchange,nil_par]
    have square : (seq (par c D) (seq (par z D) (seq (par U X) (par e D)))) = (seq i i) :=
      (Quotient.sound (.tangle (.twistSquared V) : WordEquiv false _ _)).symm
    change (seq (par (seq c (seq z (par U j))) D) (seq (par U X) (par e D))) = i
    rw [right_seq,right_seq,seq_assoc,seq_assoc,pull,← seq_assoc (par U X),
      ← seq_assoc (par z D),← seq_assoc]
    erw [square,seq_assoc,cancel']
    exact seq_one i

end Turaev94.RibbonWord
