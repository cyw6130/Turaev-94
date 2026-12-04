/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistCup

/-!
# Geometric models for recursive full twists

The cup detects the upward singleton turn. The double curl determines the
positive turn and cancellation determines its inverse. The two-disk
factorization then proves the result for every ordered boundary list.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.BundleTwist

open CategoryTheory RibbonWord SignedColor Arrows
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (M : RibbonGraphCategoryData C)
variable (h : ∀ {s t} {G : ColoredRibbonSurface C s t} {P : StandardProjection G} (d : P.SlicedProjection),
    cast (M.same s t).symm d.realization = M.evalInGeom d.readWord)
include h

/-- The turns of the upward ribbon are the right mates of both downward twist generators. -/
theorem upward_turn (i : CrossingSign) (V : C) :
    M.evalInGeom (strandTwist i (up V)) = CouponBelt.bundleArrow M (turns i) [up V] := by
  let x := SignedColor.down V
  let y := SignedColor.up V
  let η := M.evalInGeom (cup V)
  let ε := M.evalInGeom (cap V)
  let D := M.evalInGeom (twist .pos V)
  let E := M.evalInGeom (twist .neg V)
  let U := CouponBelt.bundleArrow M 1 [y]
  let W := CouponBelt.bundleArrow M (-1) [y]
  let Z (j : CrossingSign) := M.evalInGeom (zCross j V V)
  let Y (j : CrossingSign) := M.evalInGeom (RibbonWord.y j V V)
  let K := seq M (Z .neg) (Y .neg)
  let L := seq M (Z .pos) (Y .pos)
  have rel {s t} {u v : RibbonWord (C := C) s t} (r : FundamentalRelation u v) :=
    (fundamental_sound_iff M).mpr (MoveReconstructions.of_reconstruction M h) r
  have snake : seq M (par M (one M [y]) η) (par M ε (one M [y])) = one M [y] := rel (.snakeUp V)
  have de : seq M D E = one M [x] := rel (.twistPosNeg V)
  have uw : seq M U W = one M [y] := CouponBelt.bundle_comp_inverse M 1 [y]
  have kl : seq M K L = one M [x,y] := by
    have mid : seq M (Y .neg) (Z .pos) = one M [y,x] := rel (.mixedRight .pos V V)
    have outer : seq M (Z .neg) (Y .pos) = one M [x,y] := rel (.mixedLeft .neg V V)
    dsimp only [K,L]
    rw [Arrows.seq_assoc M,← Arrows.seq_assoc M (Y .neg),mid,one_seq M,outer]
  have dturn : CouponBelt.bundleArrow M 1 [x] = D :=
    (CouponBelt.evalInGeom_fullTwist_down M .pos V).symm.trans (CouponBelt.evalInGeom_fullTwist_singleton M .pos x)
  have fixed : seq M (seq M η (par M D U)) K = η := by
    have p := pair_arrow M h .pos x y
    change CouponBelt.bundleArrow M 1 [x,y] = seq M (par M (CouponBelt.bundleArrow M 1 [x]) U) K at p
    rw [dturn] at p
    exact (Arrows.seq_assoc M ..).trans ((congrArg (seq M η) p.symm).trans (cup_bundle M V))
  have moved : seq M η (par M D U) = seq M η (par M (seq M D D) (one M [y])) := by
    have eq := congrArg (fun t ↦ seq M t L) fixed
    rw [Arrows.seq_assoc M _ K L,kl,seq_one M] at eq
    exact eq.trans (cup_doubleCross M h V)
  have positive : seq M η (par M (one M [x]) U) = seq M η (par M D (one M [y])) := by
    have eq := congrArg (fun t ↦ seq M t (par M E (one M [y]))) moved
    calc
      _ = seq M η (par M (seq M D (one M [x])) (one M [y])) := by
        simpa only [Arrows.seq_assoc M,← par_seq M,seq_one M,Arrows.seq_assoc M D D E,de] using eq
      _ = _ := congrArg (fun v ↦ seq M η (par M v (one M [y]))) (seq_one M D)
  have negative : seq M η (par M (one M [x]) W) = seq M η (par M E (one M [y])) := by
    have eq := congrArg (fun t ↦ seq M t (par M E W)) positive.symm
    simpa only [Arrows.seq_assoc M,← par_seq M,one_seq M,de,uw] using eq
  have mate (j : CrossingSign) (F : Hom M [x] [x]) (G : Hom M [y] [y])
      (action : seq M η (par M (one M [x]) G) = seq M η (par M F (one M [y])))
      (word : M.evalInGeom (strandTwist j y) = seq M (par M (one M [y]) η)
        (seq M (par M (par M (one M [y]) F) (one M [y])) (par M ε (one M [y])))) :
      M.evalInGeom (strandTwist j y) = G := by
    exact word.trans ((bend_after_left M x y η ε F).symm.trans
      ((congrArg (fun w ↦ seq M (par M (one M [y]) w) (par M ε (one M [y]))) action.symm).trans
        (bend_after_right M x y η ε snake G)))
  cases i with
  | pos => exact mate .pos D U positive rfl
  | neg => exact mate .neg E W negative rfl

/-- On an arbitrary signed boundary the recursive word is the rigid rotation
used by the geometric coupon belt. -/
theorem fullTwist_model (i : CrossingSign) (s : List (SignedColor C)) :
    GeometricModel (fullTwist i s) (CouponBelt.bundle (turns i) s).val := by
  induction s with
  | nil => exact (geometricModel_iff_evalInGeom_eq M).mpr (CouponBelt.evalInGeom_fullTwist_nil M i _)
  | cons a s ih =>
    apply bundle_cons_model i a s M h _ ih
    apply (geometricModel_iff_evalInGeom_eq M).mpr
    cases a with
    | up V => exact upward_turn M h i V
    | down V =>
      exact (CouponBelt.evalInGeom_fullTwist_singleton M i (down V)).symm.trans (CouponBelt.evalInGeom_fullTwist_down M i V)

end Turaev94.RibbonGraphs.BundleTwist
