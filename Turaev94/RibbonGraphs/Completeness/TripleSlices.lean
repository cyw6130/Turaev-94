/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.TripleProjection
import Mathlib.Tactic.FinCases

/-!
# The horizontal slices of the three-band move

Index each crossing by the band that misses it. On the cut through the crossing
this band is the entire context on one side. Reading the cut therefore gives a
two-strand crossing flanked by the identity of the remaining signed color.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint

open Set CategoryTheory StandardProjection
open scoped Classical

noncomputable section

/-- Front branch of the crossing missed by band `k`. -/
def front (k : Fin 3) : Fin 3 := ![1,0,0] k

/-- Rear branch of the crossing missed by band `k`. -/
def rear (k : Fin 3) : Fin 3 := ![2,2,1] k

theorem front_lt_rear (k : Fin 3) : front k < rear k := by fin_cases k <;> decide

def cutHeight (r : Bool) (k : Fin 3) := level r (front k) (rear k)

theorem cutHeight_mem (r : Bool) (k : Fin 3) : cutHeight r k ∈ Icc (0 : ℝ) 1 :=
  level_unit r _ _ (front_lt_rear k)

theorem cutHeight_middle (r : Bool) (k : Fin 3) : cutHeight r k ∈ Icc (3/8 : ℝ) (5/8) :=
  Ioo_subset_Icc_self (level_mem r _ _ (front_lt_rear k).ne)

def cutAbscissa (r : Bool) (k : Fin 3) := abscissa r (front k) (cutHeight r k)

theorem rear_abscissa (r : Bool) (k : Fin 3) :
    abscissa r (rear k) (cutHeight r k) = cutAbscissa r k :=
  ((abscissa_eq_iff r _ _ (front_lt_rear k).ne _).mpr rfl).symm

/-- Whether the remaining band lies on the left of this crossing. -/
def onLeft (r : Bool) (k : Fin 3) : Bool := if k = 1 then !r else r

theorem abscissa_side (r : Bool) (k : Fin 3) :
    if onLeft r k then abscissa r k (cutHeight r k) < cutAbscissa r k
    else cutAbscissa r k < abscissa r k (cutHeight r k) := by
  obtain ⟨hw,ha⟩ := middle (cutHeight_middle r k)
  unfold cutAbscissa abscissa
  fin_cases k <;> cases r <;>
    norm_num [front,rear,onLeft,horizontal,cutHeight,level,bias] at *
  all_goals norm_num [ha,hw]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (r : Bool) (a b c : SignedColor C)

theorem regularColor_point (i : Fin 3) (z hz hr) :
    regularColor _ (point r a b c i z hz) hr = ![a,b,c] i := by
  rw [regularColor,tangent_point]
  change (if 0 < (if strandStart (![a,b,c] i) = .bottom then (1:ℝ) else -1) * 1
    then SignedColor.up (RibbonGraphs.strandColor (![a,b,c] i))
    else SignedColor.down (RibbonGraphs.strandColor (![a,b,c] i))) = _
  cases ![a,b,c] i <;> norm_num [strandStart,RibbonGraphs.strandColor]

theorem feature_read (i j : Fin 3) (h : i < j) :
    (feature r a b c i j h).read =
      ⟨_,_, RibbonWord.crossing .pos (![a,b,c] i) (![a,b,c] j)⟩ := by
  simp only [feature,LocalFeature.read,tangent_point,div_one,
    deriv_lt r i j h, ↓reduceIte]
  erw [regularColor_point r a b c i,regularColor_point r a b c j]

/-- Left and right cuts may contain only the point on the remaining band. -/
def context (k : Fin 3) (R : Set ℝ) (hout : cutAbscissa r k ∉ R) :
    CutContext (tangle (bias r) a b c).val (cutHeight r k) R := by
  classical
  let z := cutHeight r k
  let hz := cutHeight_mem r k
  let q := point r a b c k z hz
  refine {
    points := if abscissa r k z ∈ R then [q] else []
    complete := ?_
    ordered := ?_
    regular := ?_ }
  · intro p
    obtain ⟨i,w,hw,rfl⟩ := exists_point r a b c p
    rw [location_point]
    constructor
    · intro hp
      split at hp
      · obtain he := List.mem_singleton.mp hp
        have hloc := congrArg (fun u ↦ (tangle (bias r) a b c).val.surface.location u) he
        rw [location_point,show q = point r a b c k z hz from rfl,location_point] at hloc
        exact ⟨congrArg Prod.snd hloc, (congrArg Prod.fst hloc) ▸ by assumption⟩
      · exact (List.not_mem_nil hp).elim
    · rintro ⟨hwz,hx⟩
      change w = z at hwz
      subst w
      have hi : i = front k ∨ i = rear k ∨ i = k := by fin_cases k <;> fin_cases i <;> decide
      obtain rfl | rfl | rfl := hi
      · exact (hout hx).elim
      · exact (hout (rear_abscissa r k ▸ hx)).elim
      · simp only [ite_eq_left hx,List.mem_singleton,q]
  · split <;> simp
  · intro p _
    obtain ⟨i,w,hw,rfl⟩ := exists_point r a b c p
    rw [tangent_point]
    exact one_ne_zero

theorem context_colors (k : Fin 3) (R : Set ℝ) (hout) :
    (context r a b c k R hout).colors =
      (if abscissa r k (cutHeight r k) ∈ R then [![a,b,c] k] else []) := by
  classical
  by_cases h : abscissa r k (cutHeight r k) ∈ R
  · simp [CutContext.colors,context,h,regularColor_point]
    apply List.map_injective_iff.mpr Subtype.val_injective
    simp only [List.attach_map_subtype_val,List.map_cons,List.map_nil,ite_eq_left h]
  · simp [CutContext.colors,context,h]

/-- Transport the cut at the crossing to equal coordinates. -/
def contextAt (k : Fin 3) (side : ℝ → Set ℝ) (hout : ∀ x, x ∉ side x)
    {z x : ℝ} (hz : z = cutHeight r k) (hx : x = cutAbscissa r k) :
    CutContext (tangle (bias r) a b c).val z (side x) := by
  subst z x
  exact context r a b c k _ (hout _)

theorem contextAt_colors (k : Fin 3) (side : ℝ → Set ℝ) (hout)
    {z x : ℝ} (hz : z = cutHeight r k) (hx : x = cutAbscissa r k) :
    (contextAt r a b c k side hout hz hx).colors =
      if abscissa r k (cutHeight r k) ∈ side (cutAbscissa r k) then [![a,b,c] k] else [] := by
  subst z x
  exact context_colors r a b c k _ (hout _)

/-- Both side contexts and the crossing from the actual horizontal cut. -/
def slice (k : Fin 3) : HorizontalSlice (projection r a b c) :=
  let f := feature r a b c (front k) (rear k) (front_lt_rear k)
  let hz : (f.event.lower (projection r a b c) + f.event.upper (projection r a b c))/2 =
      cutHeight r k := by dsimp only [f]; rw [feature_lower,feature_upper]; unfold cutHeight; ring
  let hx : f.event.left (projection r a b c) = cutAbscissa r k :=
    congrArg Prod.fst (location_point ..)
  ⟨f, contextAt r a b c k Iio lt_irrefl hz hx, contextAt r a b c k Ioi lt_irrefl hz hx⟩

theorem slice_left_colors (k : Fin 3) : (slice r a b c k).leftContext.colors =
    if onLeft r k then [![a,b,c] k] else [] := by
  dsimp only [slice]
  erw [contextAt_colors r a b c k Iio lt_irrefl]
  have hs := abscissa_side r k
  cases h : onLeft r k <;> simp only [h,Bool.false_eq_true,↓reduceIte] at hs ⊢
  · exact ite_eq_right hs.not_gt
  · exact ite_eq_left hs

theorem slice_right_colors (k : Fin 3) : (slice r a b c k).rightContext.colors =
    if onLeft r k then [] else [![a,b,c] k] := by
  dsimp only [slice]
  erw [contextAt_colors r a b c k Ioi lt_irrefl]
  have hs := abscissa_side r k
  cases h : onLeft r k <;> simp only [h,Bool.false_eq_true,↓reduceIte] at hs ⊢
  · exact ite_eq_left hs
  · exact ite_eq_right hs.not_gt

end

end Turaev94.RibbonGraphs.TriplePoint
