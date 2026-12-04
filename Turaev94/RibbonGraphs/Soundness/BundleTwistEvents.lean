/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistProjection
public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelCuts

import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets

/-!
# Reading the orbital braid's crossings and contexts

The two passages meet the same ordered tail in opposite orders. Each local
reading uses the genuine depth, slope and orientation of both branches.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.BundleTwist

open Set CategoryTheory StandardProjection RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (i : CrossingSign) (a : SignedColor C) (s : List (SignedColor C))

def crossingFeature (b : Bool) (j : Fin s.length) : LocalFeature (orbitalSurface i a s) := by
  let p := headPoint i a s b j
  let q := tailPoint i a s b j j
  have regular (r : (orbitalSurface i a s).surface.CorePoint) := (tangent_height i a s r).trans_ne one_ne_zero
  have eq := paired_location i a s b j
  have h := depth_order i a s b j
  cases i <;> cases b
  · exact .crossing _ _ ⟨eq.symm,h⟩ (regular _) (regular _)
  · exact .crossing _ _ ⟨eq,h⟩ (regular _) (regular _)
  · exact .crossing _ _ ⟨eq,h⟩ (regular _) (regular _)
  · exact .crossing _ _ ⟨eq.symm,h⟩ (regular _) (regular _)

theorem feature_position (b : Bool) (j : Fin s.length) :
    let e := (crossingFeature i a s b j).event
    e.lower (projection i a s) = crossingLevel _ b j ∧ e.upper (projection i a s) = crossingLevel _ b j ∧
      e.left (projection i a s) = 1 ∧ e.right (projection i a s) = 1 := by
  have h := head_location i a s b j
  have t := (paired_location i a s b j).symm.trans h
  cases i <;> cases b <;>
    first | exact ⟨congrArg Prod.snd t,congrArg Prod.snd t,congrArg Prod.fst t,congrArg Prod.fst t⟩ |
      exact ⟨congrArg Prod.snd h,congrArg Prod.snd h,congrArg Prod.fst h,congrArg Prod.fst h⟩

def crossingReading (b : Bool) (j : Fin s.length) : (p : List (SignedColor C)) × (q : List (SignedColor C)) × RibbonWord p q :=
  if b then ⟨_,_,crossing i a s[j]⟩ else ⟨_,_,crossing i s[j] a⟩

private theorem read_pos {p q : (orbitalSurface i a s).surface.CorePoint} (over rp rq)
    {x y : SignedColor C} (colp : regularColor _ p rp = x) (colq : regularColor _ q rq = y)
    (slope : ((orbitalSurface i a s).surface.tangent q).1 / ((orbitalSurface i a s).surface.tangent q).2 <
      ((orbitalSurface i a s).surface.tangent p).1 / ((orbitalSurface i a s).surface.tangent p).2) :
    (LocalFeature.crossing p q over rp rq).read = ⟨_,_,crossing .pos x y⟩ := by
  subst x y
  exact ite_eq_left slope

private theorem read_neg {p q : (orbitalSurface i a s).surface.CorePoint} (over rp rq)
    {x y : SignedColor C} (colp : regularColor _ p rp = x) (colq : regularColor _ q rq = y)
    (slope : ¬ ((orbitalSurface i a s).surface.tangent q).1 / ((orbitalSurface i a s).surface.tangent q).2 <
      ((orbitalSurface i a s).surface.tangent p).1 / ((orbitalSurface i a s).surface.tangent p).2) :
    (LocalFeature.crossing p q over rp rq).read = ⟨_,_,crossing .neg y x⟩ := by
  subst x y
  exact ite_eq_right slope

theorem feature_read (b : Bool) (j : Fin s.length) : (crossingFeature i a s b j).read = crossingReading i a s b j := by
  have v := velocity_sign _ b j
  have th := head_tangent i a s b j
  have tt := tail_tangent i a s b j
  cases i <;> cases b
  · apply read_pos _ _ _ _ _ _ (color_point _ _ _ j.succ _ _) (color_point _ _ _ 0 _ _)
    rw [th,tt]; simpa using neg_pos.mpr v
  · apply read_pos _ _ _ _ _ _ (color_point _ _ _ 0 _ _) (color_point _ _ _ j.succ _ _)
    rw [th,tt]; simpa using neg_lt_zero.mpr v
  · apply read_neg _ _ _ _ _ _ (color_point _ _ _ 0 _ _) (color_point _ _ _ j.succ _ _)
    rw [th,tt]; simp only [div_one]; change deriv (advance s.length) _ < 0 at v; linarith
  · apply read_neg _ _ _ _ _ _ (color_point _ _ _ j.succ _ _) (color_point _ _ _ 0 _ _)
    rw [th,tt]; simp only [div_one]; change 0 < deriv (advance s.length) _ at v; linarith

theorem occurrence (e : Event (orbitalSurface i a s)) :
    e.Occurs ↔ ∃ b j, e = (crossingFeature i a s b j).event := by
  have height (p : (orbitalSurface i a s).surface.CorePoint) :
      deriv ((orbitalSurface i a s).surface.heightFunction p.1) p.2.val ≠ 0 := by
    rw [(orbitalSurface i a s).surface.deriv_heightFunction,tangent_height]
    exact one_ne_zero
  constructor
  · intro h
    cases e with
    | coupon q => exact q.elim0
    | minimum p | maximum p => exact (height p h.2.deriv_eq_zero).elim
    | crossing p q =>
      have ne : p ≠ q := fun e ↦ h.2.ne (congrArg (orbitalSurface i a s).surface.depthCoord e)
      obtain ⟨b,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := meeting i a s ne h.1 <;> refine ⟨b,j,?_⟩ <;>
        have hd := depth_order i a s b j <;> cases i <;> cases b <;> first | rfl | exact (hd.not_gt h.2).elim
  · rintro ⟨b,j,rfl⟩
    exact LocalFeature.occurs _

theorem generic : (projection i a s).IsGeneric where
  finite := ((Set.finite_range fun p : Bool × Fin s.length ↦ (crossingFeature i a s p.1 p.2).event)).subset
    (fun e he ↦ by obtain ⟨b,j,h⟩ := (occurrence i a s e).mp he; exact ⟨(b,j),h.symm⟩)
  isolated := by
    intro e g he hg ne
    obtain ⟨b,j,rfl⟩ := (occurrence ..).mp he
    obtain ⟨c,k,rfl⟩ := (occurrence ..).mp hg
    obtain ⟨lj,uj,_⟩ := feature_position i a s b j
    obtain ⟨lk,uk,_⟩ := feature_position i a s c k
    rw [uj,lk,uk,lj]
    apply lt_or_gt_of_ne
    intro eq
    have cv := (crossingLevel_spec _ b j).2.symm.trans ((congrArg (advance s.length) eq).trans (crossingLevel_spec _ c k).2)
    obtain rfl : j = k := Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel cv))
    have x := (crossingLevel_spec _ b j).1
    have y := (crossingLevel_spec _ c j).1
    cases b <;> cases c <;> first | exact ne rfl | linarith [x.1,x.2,y.1,y.2]
  critical_extremum p h := (one_ne_zero ((tangent_height i a s p).symm.trans h)).elim
  min_nondegenerate p h := by
    have eq := h.2.deriv_eq_zero
    rw [(orbitalSurface i a s).surface.deriv_heightFunction,tangent_height] at eq
    exact (one_ne_zero eq).elim
  max_nondegenerate p h := by
    have eq := h.2.deriv_eq_zero
    rw [(orbitalSurface i a s).surface.deriv_heightFunction,tangent_height] at eq
    exact (one_ne_zero eq).elim

private theorem context (b : Bool) (j : Fin s.length) (R : Set ℝ)
    (xs : List (Fin s.length)) (ord : xs.Pairwise (· < ·))
    (outside : (1:ℝ) ∉ R) (mem : ∀ l, l ∈ xs ↔ (1:ℝ) + l.val - j.val ∈ R) :
    ∃ K : CutContext (orbitalSurface i a s) (crossingLevel _ b j) R,
      K.colors = xs.map (fun l ↦ s[l]) := by
  apply CouponSlide.exists_context_of_points xs (tailPoint i a s b j)
    (reg := fun p ↦ (tangent_height i a s p).trans_ne one_ne_zero)
  · intro p
    constructor
    · intro h
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      rw [tail_location]
      exact ⟨rfl,(mem l).mp hl⟩
    · rintro ⟨hz,hr⟩
      obtain rfl|⟨l,rfl⟩ := level_fiber i a s b j p hz
      · rw [head_location] at hr
        exact (outside hr).elim
      · rw [tail_location] at hr
        exact List.mem_map.mpr ⟨l,(mem l).mpr hr,rfl⟩
  · simp only [tail_location]
    exact ord.imp fun {x y} h ↦ by linarith [show (x.val:ℝ) < y.val by exact_mod_cast h]
  · intro l
    exact color_point i a s l.succ _ _

theorem exists_orbital_slice (b : Bool) (j : Fin s.length) (L R : List (Fin s.length))
    (split : L ++ j :: R = List.finRange _) :
    ∃ S : HorizontalSlice (projection i a s), S.feature = crossingFeature i a s b j ∧
      S.leftContext.colors = L.map (fun l ↦ s[l]) ∧ S.rightContext.colors = R.map (fun l ↦ s[l]) := by
  have ord := List.pairwise_lt_finRange s.length
  rw [← split] at ord
  obtain ⟨lo,rr,across⟩ := List.pairwise_append.mp ord
  obtain ⟨above,ro⟩ := List.pairwise_cons.mp rr
  have below : ∀ l ∈ L, l < j := fun l hl ↦ across l hl j (.head _)
  have all (l : Fin s.length) : l ∈ L ∨ l = j ∨ l ∈ R := by
    have m := List.mem_finRange l
    rwa [← split,List.mem_append,List.mem_cons] at m
  have sideL (l : Fin s.length) : ((1:ℝ)+l.val-j.val ∈ Iio 1) ↔ l < j := by
    rw [mem_Iio]; exact (by constructor <;> intro h <;> first | exact_mod_cast (show (l.val:ℝ) < j.val by linarith) |
      linarith [show (l.val:ℝ) < j.val by exact_mod_cast h])
  have sideR (l : Fin s.length) : ((1:ℝ)+l.val-j.val ∈ Ioi 1) ↔ j < l := by
    rw [mem_Ioi]; exact (by constructor <;> intro h <;> first | exact_mod_cast (show (j.val:ℝ) < l.val by linarith) |
      linarith [show (j.val:ℝ) < l.val by exact_mod_cast h])
  obtain ⟨ll,hl⟩ := context i a s b j (Iio 1) L lo (lt_irrefl _) (by
    intro l
    rw [sideL]
    exact ⟨below l,fun lt ↦ (all l).resolve_right (by rintro (rfl|hr); exacts [lt_irrefl _ lt,(above l hr).not_gt lt])⟩)
  obtain ⟨rr,hr⟩ := context i a s b j (Ioi 1) R ro (lt_irrefl _) (by
    intro l
    rw [sideR]
    exact ⟨above l,fun lt ↦ ((all l).resolve_left (fun hl ↦ (below l hl).not_gt lt)).resolve_left lt.ne'⟩)
  obtain ⟨hlo,hhi,hleft,hright⟩ := feature_position i a s b j
  have assemble {z x y : ℝ} (hz : z = crossingLevel _ b j) (hx : x = 1) (hy : y = 1) :
      ∃ (l : CutContext (orbitalSurface i a s) z (Iio x)) (r : CutContext (orbitalSurface i a s) z (Ioi y)),
        l.colors = L.map (fun l ↦ s[l]) ∧ r.colors = R.map (fun l ↦ s[l]) := by
    subst z x y
    exact ⟨ll,rr,hl,hr⟩
  obtain ⟨l,r,el,er⟩ := assemble ((congrArg (· / 2) (congrArg₂ (· + ·) hlo hhi)).trans (by ring)) hleft hright
  exact ⟨⟨_,l,r⟩,rfl,el,er⟩

end Turaev94.RibbonGraphs.BundleTwist
