/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistSlicing
public import Turaev94.RibbonGraphs.Soundness.BundleTwistMates

/-!
# The bundle and word calculations at a cup

A rigid turn of the two outputs fixes the cup. Bending the inverse of the
two crossings back onto one downward strand gives Turaev's double curl.
Reconstruction on the curl therefore computes the action of the turn on
the two free legs independently of any coupon move.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.BundleTwist

open CategoryTheory MonoidalCategory RibbonWord SignedColor Arrows
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (M : RibbonGraphCategoryData C)
variable (h : ∀ {s t} {G : ColoredRibbonSurface C s t} {P : StandardProjection G} (d : P.SlicedProjection),
    cast (M.same s t).symm d.realization = M.evalInGeom d.readWord)

theorem localSpins_arrow (n : ℤ) (a : SignedColor C) (s : List (SignedColor C)) :
    cast (M.same _ _).symm (localSpins n a s).val.isotopyClass =
      par M (CouponBelt.bundleArrow M n [a]) (CouponBelt.bundleArrow M n s) := by
  let := M.category
  let := M.monoidal
  let P := placement n a s
  have he := (M.juxtaposition (centered n [a]) (centered n s)).2 _ ⟨P.juxtaposition⟩
  have e (b : List (SignedColor C)) : (centered n b).isotopyClass = (CouponBelt.bundle n b).val.isotopyClass :=
    ((recenter b.length n).ambientIsotopic_mapColoredSurface _ (recenter_collared ..)).isotopyClass_eq.symm
  erw [e [a],e s] at he
  exact (congrArg (cast (M.same _ _).symm) (ambientIsotopic_localSpins n a s).isotopyClass_eq.symm).trans
    (eq_of_heq (he.trans (par_heq M _ _).symm))

private theorem right_single (i : CrossingSign) (a b : SignedColor C) :
    WordEquiv false (crossRight i a [b]) (crossing i a b) := by
  exact (WordEquiv.comp (.tensorUnitRight _) (.tensorId [b] [a])).trans (.compId _)

private theorem left_single (i : CrossingSign) (a b : SignedColor C) :
    WordEquiv false (crossLeft i a [b]) (crossing i b a) := by
  exact (WordEquiv.comp (.tensorId [b] [a]) (.tensorUnitRight _)).trans (.idComp _)

include h in
theorem pair_arrow (i : CrossingSign) (a b : SignedColor C) :
    CouponBelt.bundleArrow M (turns i) [a,b] =
      seq M (par M (CouponBelt.bundleArrow M (turns i) [a]) (CouponBelt.bundleArrow M (turns i) [b]))
        (seq M (M.evalInGeom (crossing i a b)) (M.evalInGeom (crossing i b a))) := by
  have ef := evalInGeom_eq_of_tangle_equiv_of_moveReconstructions M (.of_reconstruction M h)
    (WordEquiv.comp (right_single i a b) (left_single i a b))
  have orbit := ((orbit_model i a [b] M h).evalInGeom_eq M).symm.trans ef
  exact (bundleArrow_eq_localSpins_comp_orbit (turns i) a [b] M).trans
    (congrArg₂ (seq M) (localSpins_arrow M _ _ _) orbit)

theorem cup_bundle (V : C) :
    seq M (M.evalInGeom (cup V)) (CouponBelt.bundleArrow M 1 [down V,up V]) = M.evalInGeom (cup V) := by
  let := M.category
  have eq := CouponBelt.bundle_belt M (-1) (Bend.coloredCup V .bottom).val rfl
  have empty : CouponBelt.bundleArrow M (-1) ([] : List (SignedColor C)) = one M [] :=
    (CouponBelt.evalInGeom_fullTwist_nil M .neg (-1)).symm
  change seq M (CouponBelt.bundleArrow M (-1) []) (seq M (M.evalInGeom (cup V)) (CouponBelt.bundleArrow M 1 [down V,up V])) = _ at eq
  rw [empty,one_seq M] at eq
  exact eq

include h in
theorem cup_doubleCross (V : C) :
    seq M (M.evalInGeom (cup V)) (seq M (M.evalInGeom (zCross .pos V V)) (M.evalInGeom (RibbonWord.y .pos V V))) =
      seq M (M.evalInGeom (cup V))
        (par M (seq M (M.evalInGeom (twist .pos V)) (M.evalInGeom (twist .pos V))) (one M [up V])) := by
  let x := SignedColor.down V
  let y := SignedColor.up V
  let η := M.evalInGeom (cup V)
  let ε := M.evalInGeom (cap V)
  let Z := M.evalInGeom (zCross .pos V V)
  let Y := M.evalInGeom (RibbonWord.y .pos V V)
  let X := M.evalInGeom (xCross .pos V V)
  let D := M.evalInGeom (twist .pos V)
  let g : Hom M [y,x,x] [x] := seq M (par M (one M [y]) X) (par M ε (one M [x]))
  have rel {p q} {u v : RibbonWord (C := C) p q} (r : FundamentalRelation u v) :=
    (fundamental_sound_iff M).mpr (MoveReconstructions.of_reconstruction M h) r
  have downSnake : seq M (par M η (one M [x])) (par M (one M [x]) ε) = one M [x] := rel (.snakeDown V)
  have upSnake : seq M (par M (one M [y]) η) (par M ε (one M [y])) = one M [y] := rel (.snakeUp V)
  have expand : Y = seq M (par M (one M [y,x]) η) (par M g (one M [y])) := by
    dsimp only [g]
    rw [right_seq,eq_of_heq (par_assoc M ε (one M [x]) (one M [y])),par_one M [x] [y]]
    rfl
  have contracted : seq M (par M Y (one M [x])) (par M (one M [x]) ε) = g := by
    rw [expand]
    exact contract_mate M x y η ε downSnake g
  let w := seq M η (seq M Z Y)
  have computed : seq M (par M w (one M [x])) (par M (one M [x]) ε) = seq M D D := by
    dsimp only [w]
    rw [right_seq,right_seq,Arrows.seq_assoc M,Arrows.seq_assoc M,contracted]
    exact (rel (.twistSquared V)).symm
  exact (name_after_bend M x y η ε upSnake w).symm.trans (congrArg (fun k ↦ seq M η (par M k (one M [y]))) computed)

end Turaev94.RibbonGraphs.BundleTwist
