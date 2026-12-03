/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.OrderedSheets
import Turaev94.RibbonGraphs.ProjectionProofs.CutEvolution
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices

/-!
# The two signed cuts at a crossing

At the crossing height the two coincident branches are precisely the overpass
and the underpass. Their slopes determine their one-sided order. All branches
from the left and right contexts retain their order and signed colors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Filter Set
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem eventually_cut_two (side : Base) {z center x : ℝ} (mid : center = z)
    (L : CutContext G center (Iio x)) (R : CutContext G center (Ioi x))
    (a b : RegularPoint G) (ha : G.surface.location a.val = (x,z))
    (hb : G.surface.location b.val = (x,z)) (order : precedes_on_side G side a.val b.val)
    (two : ∀ p, G.surface.location p = (x,z) → p = a.val ∨ p = b.val)
    (inter : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z → G.surface.InteriorParameter p) :
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ M : CutContext G w univ,
      M.colors = (L.colors ++ [regularColor G a.val a.property,regularColor G b.val b.property]) ++
        R.colors := by
  subst center
  let pts := (L.regularPoints ++ [a,b]) ++ R.regularPoints
  have mem (u : RegularPoint G) : u ∈ pts ↔ u.val ∈ L.points ∨ u = a ∨ u = b ∨ u.val ∈ R.points := by
    simp [pts,L.mem_regularPoints,R.mem_regularPoints]
  have left {u : RegularPoint G} (hu : u ∈ L.regularPoints) := (L.complete _).mp ((L.mem_regularPoints _).mp hu)
  have right {u : RegularPoint G} (hu : u ∈ R.regularPoints) := (R.complete _).mp ((R.mem_regularPoints _).mp hu)
  have level (u : RegularPoint G) (hu : u ∈ pts) : (G.surface.location u.val).2 = z := by
    rcases (mem u).mp hu with hl | rfl | rfl | hr
    · exact ((L.complete _).mp hl).1
    · exact congrArg Prod.snd ha
    · exact congrArg Prod.snd hb
    · exact ((R.complete _).mp hr).1
  have cover (q : G.surface.CorePoint) (hq : (G.surface.location q).2 = z) :
      ∃ u ∈ pts, u.val = q := by
    rcases lt_trichotomy (G.surface.location q).1 x with hl | he | hr
    · have h := (L.complete _).mpr ⟨hq,hl⟩
      exact ⟨⟨q,L.regular q h⟩,(mem _).mpr (.inl h),rfl⟩
    · rcases two q (Prod.ext he hq) with rfl | rfl
      · exact ⟨a,(mem _).mpr (.inr (.inl rfl)),rfl⟩
      · exact ⟨b,(mem _).mpr (.inr (.inr (.inl rfl))),rfl⟩
    · have h := (R.complete _).mpr ⟨hq,hr⟩
      exact ⟨⟨q,R.regular q h⟩,(mem _).mpr (.inr (.inr (.inr h))),rfl⟩
  have ord : pts.Pairwise fun u v ↦ precedes_on_side G side u.val v.val := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨L.ordered_regularPoints side,by simpa using order,?_⟩,
      R.ordered_regularPoints side,?_⟩
    · intro u hu v hv
      obtain rfl | rfl : v = a ∨ v = b := by simpa using hv
      · exact Or.inl ((left hu).2.trans_eq (congrArg Prod.fst ha).symm)
      · exact Or.inl ((left hu).2.trans_eq (congrArg Prod.fst hb).symm)
    · intro u hu v hv
      rcases List.mem_append.mp hu with hl | hm
      · exact Or.inl ((left hl).2.trans (right hv).2)
      · obtain rfl | rfl : u = a ∨ u = b := by simpa using hm
        · exact Or.inl ((congrArg Prod.fst ha).trans_lt (right hv).2)
        · exact Or.inl ((congrArg Prod.fst hb).trans_lt (right hv).2)
  filter_upwards [eventually_exists_cutContext_of_ordered_branches side pts
    (fun u hu ↦ ⟨level u hu,inter _ (level u hu)⟩) cover ord] with w ⟨M,hM⟩
  exact ⟨M,by simpa only [pts,List.map_append,List.map_cons,List.map_nil,CutContext.colors_regularPoints]
    using hM⟩

/-- The complete cut on each side of a crossing agrees with the corresponding
boundary of the generator read by its horizontal slice. -/
theorem IsGeneric.eventually_exists_cutContext_crossing (hg : D.IsGeneric) (S : HorizontalSlice D)
    {p q : G.surface.CorePoint} (he : S.feature.event = .crossing p q) (side : Base) :
    let z := (G.surface.location p).2
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ L : CutContext G w univ,
      L.colors = side.select S.bottom S.top := by
  obtain ⟨F,L,R⟩ := S
  cases F with
  | crossing a b hc hp hq =>
    cases he
    let a : RegularPoint G := ⟨_,hp⟩
    let b : RegularPoint G := ⟨_,hq⟩
    let z := (G.surface.location a.val).2
    let x := (G.surface.location a.val).1
    have mid : (z+z)/2 = z := by ring
    have bLoc : G.surface.location b.val = (x,z) := hc.1.symm
    have two (r : G.surface.CorePoint) := D.double_points _ _ r hc
    have hz : z ∈ Ioo 0 1 := G.surface.core_height_interior (D.interior_crossings _ _ hc).1
    have inter := interiorParameter_of_height_off_coupons (D := D) hz (fun c hit ↦ by
      have contra := hg.eq_of_height_mem (e := .crossing a.val b.val) hc (f := .coupon c) trivial
        (show z ∈ Icc _ _ from ⟨le_rfl,le_rfl⟩) hit
      cases contra)
    have ne : G.surface.heightSlope a.val ≠ G.surface.heightSlope b.val := by
      intro eq
      have cross := (div_eq_div_iff hp hq).mp eq
      apply D.transverse _ _ hc
      exact sub_eq_zero.mpr (cross.trans (mul_comm ..))
    have getAB (side : Base) (h : side.select (G.surface.heightSlope b.val < G.surface.heightSlope a.val)
        (G.surface.heightSlope a.val < G.surface.heightSlope b.val)) :=
      eventually_cut_two side mid L R a b rfl bLoc (.inr ⟨(congrArg Prod.fst hc.1),h⟩) two inter
    have getBA (side : Base) (h : side.select (G.surface.heightSlope a.val < G.surface.heightSlope b.val)
        (G.surface.heightSlope b.val < G.surface.heightSlope a.val)) :=
      eventually_cut_two side mid L R b a bLoc rfl (.inr ⟨(congrArg Prod.fst hc.1).symm,h⟩)
        (fun r hr ↦ (two r hr).symm) inter
    let A := regularColor G p hp
    let B := regularColor G q hq
    rcases lt_or_gt_of_ne ne with h | h
    · have read : (LocalFeature.crossing p q hc hp hq).read =
          ⟨[B,A],[A,B],RibbonWord.crossing .neg B A⟩ := by
        dsimp only [LocalFeature.read]
        split
        · rename_i impossible
          exact (h.not_gt impossible).elim
        · rfl
      cases side <;> dsimp only [Base.select,HorizontalSlice.bottom,HorizontalSlice.top] <;> rw [read]
      · exact getBA .bottom h
      · exact getAB .top h
    · have read : (LocalFeature.crossing p q hc hp hq).read =
          ⟨[A,B],[B,A],RibbonWord.crossing .pos A B⟩ := by
        dsimp only [LocalFeature.read]
        split
        · rfl
        · rename_i impossible
          exact (impossible h).elim
      cases side <;> dsimp only [Base.select,HorizontalSlice.bottom,HorizontalSlice.top] <;> rw [read]
      · exact getAB .bottom h
      · exact getBA .top h
  | minimum _ _ | maximum _ _ | coupon _ => cases he

end Turaev94.RibbonGraphs.StandardProjection
