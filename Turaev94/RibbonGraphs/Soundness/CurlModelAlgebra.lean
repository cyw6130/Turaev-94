/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CurlModel
import Turaev94.RibbonGraphs.Soundness.InverseModels
import Turaev94.RibbonGraphs.Soundness.MixedTwistSlide

/-!
# Splitting the double curl into a drawn curl and a twist

Slide the negative twist in the opposite cup through the downward crossing
and the cap. This separates the expanded positive curl from one full twist
using the strict monoidal laws, the twist slide and the inverse pairs.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory MonoidalCategory SignedColor RibbonGraphs

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {a b c d e f : List (SignedColor C)}

namespace CurlCalculation

private def wordSetoid (a b : List (SignedColor C)) : Setoid (RibbonWord a b) where
  r f g := ∀ M : RibbonGraphCategoryData C, M.evalInGeom f = M.evalInGeom g
  iseqv := ⟨fun _ _ ↦ rfl, fun h M ↦ (h M).symm, fun h k M ↦ (h M).trans (k M)⟩

private abbrev Q (a b : List (SignedColor C)) := Quotient (wordSetoid a b)

private def cl (v : RibbonWord a b) : Q a b := Quotient.mk _ v

private def seq (u : Q a b) (v : Q b c) : Q a c :=
  Quotient.map₂ comp (fun f f' hu g g' hv M ↦ by
    change ∀ N : RibbonGraphCategoryData C, N.evalInGeom f = N.evalInGeom f' at hu
    change ∀ N : RibbonGraphCategoryData C, N.evalInGeom g = N.evalInGeom g' at hv
    exact congrArg₂ (@CategoryStruct.comp (RibbonGraphCat C) M.category.toCategoryStruct a b c)
      (hu M) (hv M)) u v

@[elab_without_expected_type] private def par (u : Q a b) (v : Q c d) : Q (a ++ c) (b ++ d) :=
  Quotient.map₂ tensor (fun _ _ hu _ _ hv M ↦ by
    let := M.category
    let := M.monoidal
    exact congrArg₂ (fun x y ↦ @Quiver.Hom.cast (RibbonGraphCat C) M.category.toQuiver _ _ _ _ (M.append a c) (M.append b d) (x ⊗ₘ y))
      (hu M) (hv M)) u v

private def one (a : List (SignedColor C)) := cl (id a)


private theorem seq_assoc (u : Q a b) (v : Q b c) (w : Q c d) :
    (seq (seq u v) w) = (seq u (seq v w)) := by
  induction u using Quotient.inductionOn with | _ u =>
    induction v using Quotient.inductionOn with | _ v =>
      induction w using Quotient.inductionOn with | _ w =>
        exact Quotient.sound (fun M ↦ @Category.assoc (RibbonGraphCat C) M.category _ _ _ _ _ _ _)

private theorem one_seq (u : Q a b) : (seq (one a) u) = u := by
  induction u using Quotient.inductionOn with | _ u =>
    exact Quotient.sound (fun M ↦ @Category.id_comp (RibbonGraphCat C) M.category _ _ _)

private theorem seq_one (u : Q a b) : (seq u (one b)) = u := by
  induction u using Quotient.inductionOn with | _ u =>
    exact Quotient.sound (fun M ↦ @Category.comp_id (RibbonGraphCat C) M.category _ _ _)

private theorem par_seq (u : Q a b) (v : Q b c) (w : Q d e) (x : Q e f) :
    (par (seq u v) (seq w x)) = (seq (par u w) (par v x)) := by
  induction u using Quotient.inductionOn with | _ u =>
    induction v using Quotient.inductionOn with | _ v =>
      induction w using Quotient.inductionOn with | _ w =>
        induction x using Quotient.inductionOn with | _ x =>
          exact Quotient.sound (fun M ↦ @evalInGeom_interchange _ _ _ _ _ M.category M.monoidal (fun a ↦ a) M.same M.append _ _ _ _ _ _ u v w x)

private theorem par_one (a b : List (SignedColor C)) :
    (par (one a) (one b)) = one (a ++ b) :=
  Quotient.sound (fun M ↦ @evalInGeom_tensor_id _ _ _ _ _ M.category M.monoidal (fun a ↦ a) M.same M.append a b)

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
    exact Quotient.sound (fun M ↦ @evalInGeom_tensor_unit_left _ M.category M.monoidal _ _ _ _ (fun a ↦ a) M.same M.append _ _ M.unit (fun x ↦ (M.unitors x).1) u)

private theorem single_par_assoc {A B : SignedColor C} (u : Q [A] [B]) (v : Q c d) (w : Q e f) :
    (par (par u v) w) = (par u (par v w)) := by
  induction u using Quotient.inductionOn with | _ u =>
    induction v using Quotient.inductionOn with | _ v =>
      induction w using Quotient.inductionOn with | _ w =>
        exact Quotient.sound (fun M ↦ @evalInGeom_tensor_assoc _ M.category M.monoidal _ _ _ _ (fun a ↦ a) M.same M.append _ _ _ _ _ _ M.assoc u v w)

private def Commutes (u : Q a b) (i : Q a a) (j : Q b b) : Prop := (seq i u) = (seq u j)

private theorem Commutes.par {u : Q a b} {v : Q c d} {i : Q a a} {j : Q b b}
    {k : Q c c} {l : Q d d} (hu : Commutes u i j) (hv : Commutes v k l) :
    Commutes (par u v) (par i k) (par j l) := by
  unfold Commutes at *
  rw [← par_seq, ← par_seq, hu, hv]

private theorem commutes_one (u : Q a b) : Commutes u (one a) (one b) := (one_seq u).trans (seq_one u).symm

private theorem x_commutes_twist (s : CrossingSign) (V : C) :
    Commutes (cl (xCross s V V)) (par (cl (twist .pos V)) (one [down V]))
      (par (one [down V]) (cl (twist .pos V))) := by
  have slide : (seq (par (one [down V]) (cl (twist .pos V))) (cl (xCross s.reverse V V))) =
      (seq (cl (xCross s.reverse V V)) (par (cl (twist .pos V)) (one [down V]))) :=
    Quotient.sound (fun M ↦ CrossingTwist.evalInGeom_x_twist M s.reverse V V)
  have cancel (t : CrossingSign) : (seq (cl (xCross t V V)) (cl (xCross t.reverse V V))) =
      one [down V,down V] := by
    exact Quotient.sound (fun M ↦ @evalInGeom_crossing_cancel _ _ _ _ _ M.category M.monoidal
      (fun x ↦ x) M.same M.append M.vertical (fun G H ↦ (M.stack G H).2) t V V)
  cases s <;> exact move_across_inverse (cancel _) (cancel _) slide

private theorem commutes_inverse {u : Q a b} {i i' : Q a a} {j j' : Q b b}
    (hu : Commutes u i j) (hi : (seq i' i) = one a) (hj : (seq j j') = one b) :
    Commutes u i' j' := by
  unfold Commutes at *
  calc
    _ = (seq i' (seq u (seq j j'))) := by rw [hj, seq_one]
    _ = (seq i' (seq (seq i u) j')) := by rw [hu, seq_assoc]
    _ = _ := by rw [seq_assoc i, right_cancel_pair hi]

private theorem downwardCurl_eq (V : C) :
    cl (downwardCurl .pos V) = seq (cl (doubleCurl V)) (cl (twist .neg V)) := by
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
  have cancel : (seq j i) = D := Quotient.sound (fun M ↦ @evalInGeom_twist_cancel _ _ _ _ _ M.category M.monoidal (fun x ↦ x) M.same M.append M.vertical (fun G H ↦ (M.stack G H).2) .neg V)
  have cancel' : (seq i j) = D := Quotient.sound (fun M ↦ @evalInGeom_twist_cancel _ _ _ _ _ M.category M.monoidal (fun x ↦ x) M.same M.append M.vertical (fun G H ↦ (M.stack G H).2) .pos V)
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
  change seq (par (seq c (seq z (par U j))) D) (seq (par U X) (par e D)) =
    seq (seq (par c D) (seq (par z D) (seq (par U X) (par e D)))) j
  rw [right_seq, right_seq, seq_assoc, seq_assoc, pull]
  simp only [seq_assoc, D]

end CurlCalculation

/-- In the geometric category the double curl factors as the expanded positive
blackboard curl followed by a positive twist. -/
theorem evalInGeom_doubleCurl (M : RibbonGraphCategoryData C) (V : C) :
    M.evalInGeom (doubleCurl V) = M.evalInGeom ((downwardCurl .pos V).comp (twist .pos V)) := by
  let := M.category
  have split := Quotient.exact (CurlCalculation.downwardCurl_eq V) M
  have cancel := @evalInGeom_twist_cancel _ _ _ _ _ M.category M.monoidal
    (fun x ↦ x) M.same M.append M.vertical (fun G H ↦ (M.stack G H).2) .neg V
  change M.evalInGeom (downwardCurl .pos V) =
    M.evalInGeom (doubleCurl V) ≫ M.evalInGeom (twist .neg V) at split
  change M.evalInGeom (twist .neg V) ≫ M.evalInGeom (twist .pos V) = 𝟙 _ at cancel
  change _ = M.evalInGeom (downwardCurl .pos V) ≫ _
  rw [split]
  exact ((@Category.assoc (RibbonGraphCat C) M.category _ _ _ _ _ _ _).trans
    ((congrArg (M.evalInGeom (doubleCurl V) ≫ ·) cancel).trans
      (@Category.comp_id (RibbonGraphCat C) M.category _ _ _))).symm

private theorem cancel_right_inverse {R : Type*} [Category* R] {a b : R} (i j : b ⟶ b)
    (h : i ≫ j = 𝟙 b) (f g : a ⟶ b) : f ≫ i = g ≫ i ↔ f = g := by
  refine ⟨fun e ↦ ?_,fun e ↦ e ▸ rfl⟩
  simpa only [Category.assoc,h,Category.comp_id] using congrArg (· ≫ j) e

/-- The squared-twist relation is equivalent to reconstruction on the three
actual fibers of any positive blackboard curl. -/
theorem evalInGeom_twistSquared_iff_curl (M : RibbonGraphCategoryData C)
    (D : Curl.Drawing .pos) (V : C) {P : StandardProjection (D.tangle V).val}
    (d : P.SlicedProjection) :
    M.evalInGeom ((twist .pos V).comp (twist .pos V)) = M.evalInGeom (doubleCurl V) ↔
      M.evalInGeom d.readWord = cast (M.same _ _).symm d.realization := by
  let := M.category
  rw [D.evalInGeom_readWord_eq_realization_iff V M d,evalInGeom_doubleCurl]
  have h := @evalInGeom_twist_cancel _ _ _ _ _ M.category M.monoidal
    (fun x ↦ x) M.same M.append M.vertical (fun G H ↦ (M.stack G H).2) .pos V
  exact (@cancel_right_inverse (RibbonGraphCat C) M.category _ _ _ _ h _ _).trans eq_comm


end Turaev94.RibbonWord
