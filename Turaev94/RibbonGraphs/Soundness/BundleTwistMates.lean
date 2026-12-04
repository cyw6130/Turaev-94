/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistArrows

/-!
# Bending a geometric arrow around a cup

The snake identities make a two-ended cup faithful in either free leg.
The last calculation straightens a bent crossing when its extra output
is attached to an evaluation.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.BundleTwist.Arrows

open CategoryTheory
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (M : RibbonGraphCategoryData C) (x y : SignedColor C)

private theorem right_pair {p q : List (SignedColor C)} (u : Hom M p q) (x y : SignedColor C) :
    HEq (par M (par M u (one M [x])) (one M [y])) (par M u (one M [x,y])) :=
  (par_assoc M ..).trans (heq_of_eq (congrArg (par M u) (par_one M [x] [y])))

private theorem left_pair {p q : List (SignedColor C)} (x y : SignedColor C) (u : Hom M p q) :
    par M (one M [x,y]) u = par M (one M [x]) (par M (one M [y]) u) :=
  (congrArg (fun k ↦ par M k u) (par_one M [x] [y])).symm.trans (eq_of_heq (par_assoc M ..))

variable (η : Hom M [] [x,y]) (ε : Hom M [y,x] [])
variable (down : seq M (par M η (one M [x])) (par M (one M [x]) ε) = one M [x])
variable (up : seq M (par M (one M [y]) η) (par M ε (one M [y])) = one M [y])

include up in
theorem name_after_bend (w : Hom M [] [x,y]) :
    seq M η (par M (seq M (par M w (one M [x])) (par M (one M [x]) ε)) (one M [y])) = w := by
  have create : seq M η (par M w (one M [x,y])) = seq M w (par M (one M [x,y]) η) := by
    have h := (par_then_left M w η).trans (par_then_right M w η).symm
    rw [empty_left,eq_of_heq (empty_right M w)] at h
    exact h
  rw [right_seq,eq_of_heq (right_pair M w x y),eq_of_heq (par_assoc M (one M [x]) ε (one M [y])),
    ← seq_assoc,create,seq_assoc,left_pair M x y η,← left_seq,up,par_one M [x] [y]]
  exact seq_one M w

include up in
theorem bend_after_right (v : Hom M [y] [y]) :
    seq M (par M (one M [y]) (seq M η (par M (one M [x]) v))) (par M ε (one M [y])) = v := by
  have pull : seq M (par M (one M [y,x]) v) (par M ε (one M [y])) = seq M (par M ε (one M [y])) v := by
    have h := (par_then_left M ε v).trans (par_then_right M ε v).symm
    rwa [empty_left] at h
  rw [left_seq,seq_assoc,← left_pair,pull,← seq_assoc,up]
  exact one_seq M v

theorem bend_after_left (v : Hom M [x] [x]) :
    seq M (par M (one M [y]) (seq M η (par M v (one M [y])))) (par M ε (one M [y])) =
      seq M (par M (one M [y]) η) (seq M (par M (par M (one M [y]) v) (one M [y])) (par M ε (one M [y]))) := by
  rw [left_seq,seq_assoc,eq_of_heq (par_assoc M (one M [y]) v (one M [y]))]

include down in
theorem contract_mate (g : Hom M [y,x,x] [x]) :
    seq M (par M (seq M (par M (one M [y,x]) η) (par M g (one M [y]))) (one M [x]))
      (par M (one M [x]) ε) = g := by
  have pull : seq M (par M g (one M [y,x])) (par M (one M [x]) ε) =
      seq M (par M (one M [y,x,x]) ε) g := by
    have h := (par_then_right M g ε).trans (par_then_left M g ε).symm
    rwa [eq_of_heq (empty_right M g)] at h
  have third : par M (one M [y,x,x]) ε = par M (one M [y,x]) (par M (one M [x]) ε) :=
    (congrArg (fun k ↦ par M k ε) (par_one M [y,x] [x])).symm.trans (eq_of_heq (par_assoc M ..))
  rw [right_seq,seq_assoc,eq_of_heq (right_pair M g y x),pull,third,← seq_assoc,
    eq_of_heq (par_assoc M (one M [y,x]) η (one M [x])),← left_seq,down,par_one M [y,x] [x]]
  exact one_seq M g

end Turaev94.RibbonGraphs.BundleTwist.Arrows
