/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.TripleCrossings
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Generic projections of the Reidemeister III configurations

The three distinct crossing levels give all the events. Nonzero height velocity
excludes extrema, and the slopes at the crossings are respectively 4, 0 and −4
for the three cores. The frontmost branch always has the greater slope.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint

open CategoryTheory Set StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (r : Bool) (a b c : SignedColor C)

/-- The two distinct branches at a crossing have strictly ordered horizontal velocities. -/
theorem deriv_lt (i j : Fin 3) (h : i < j) :
    deriv (abscissa r j) (level r i j) < deriv (abscissa r i) (level r i j) := by
  have hz := level_mem r i j h.ne
  rw [abscissa_deriv hz, abscissa_deriv hz]
  have hij : (i.val : ℝ) < j.val := Nat.cast_lt.mpr h
  linarith

private theorem level_right_injective (i : Fin 3) : Function.Injective (level r i) := by
  intro j k he
  apply Fin.ext
  cases r <;> norm_num [level,bias] at he <;> exact he

/-- The blackboard projection of each of the two smooth lifts. -/
def projection : StandardProjection (tangle (bias r) a b c).val where
  frame q := q.elim0
  flat q := q.elim0
  disjoint_frames q := q.elim0
  coupon_blackboard q := q.elim0
  annulus_blackboard q := q.elim0
  band_blackboard i := by
    intro p _
    change 0 < pictureArea (picture (fderiv ℝ (shiftedParam i _ _) p _))
      (picture (fderiv ℝ (shiftedParam i _ _) p _))
    change Fin 3 at i
    erw [shiftedParam_fderiv i (contDiff_horizontal (bias r) i) (contDiff_depth i)]
    norm_num [pictureArea,picture,verticalLinear,shiftLinear]
  coupon_contacts _ q := q.elim0
  regular p := by
    obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
    rw [tangent_point]
    exact fun h ↦ one_ne_zero (congrArg Prod.snd h)
  separated_depth p q hn he := by
    obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
    obtain ⟨j,w,hw,rfl⟩ := exists_point r a b c q
    simp only [location_point,Prod.mk.injEq] at he
    obtain ⟨hx,rfl⟩ := he
    have hij : i ≠ j := by rintro rfl; exact hn rfl
    obtain rfl := (abscissa_eq_iff r i j hij z).mp hx
    rw [depth_point,depth_point,depth,depth,
      (middle (Ioo_subset_Icc_self (level_mem r i j hij))).1,mul_one,mul_one]
    exact fun h ↦ hij (Fin.ext (Nat.cast_injective (R := ℝ) (sub_left_inj.mp h)))
  double_points p q u hp he := by
    obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
    obtain ⟨j,w,hw,rfl⟩ := exists_point r a b c q
    obtain ⟨k,v,hv,rfl⟩ := exists_point r a b c u
    obtain ⟨hij,hz',rfl⟩ := (overcrossing_point_iff ..).mp hp
    obtain ⟨hx,rfl⟩ := (Prod.mk.inj ((location_point ..).symm.trans (he.trans (location_point ..))))
    by_cases hik : i = k
    · subst k; exact Or.inl rfl
    · obtain rfl := level_right_injective r i (hz'.symm.trans ((abscissa_eq_iff r i k hik _).mp hx.symm))
      exact Or.inr rfl
  transverse p q hp := by
    obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
    obtain ⟨j,w,hw,rfl⟩ := exists_point r a b c q
    obtain ⟨hij,rfl,rfl⟩ := (overcrossing_point_iff ..).mp hp
    rw [tangent_point,tangent_point]
    simpa only [pictureArea,mul_one,one_mul,sub_ne_zero] using (deriv_lt r i j hij).ne'
  interior_crossings p q hp := by
    obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
    obtain ⟨j,w,hw,rfl⟩ := exists_point r a b c q
    obtain ⟨hij,rfl,rfl⟩ := (overcrossing_point_iff ..).mp hp
    have h := level_mem r i j hij.ne
    have hm : level r i j ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h.1],by linarith [h.2]⟩
    exact ⟨hm,hm⟩

theorem level_unit (i j : Fin 3) (h : i < j) : level r i j ∈ Icc (0 : ℝ) 1 := by
  have hm := level_mem r i j h.ne
  exact ⟨by linarith [hm.1],by linarith [hm.2]⟩

/-- The local crossing of strands `i` and `j`. -/
def feature (i j : Fin 3) (h : i < j) : LocalFeature (tangle (bias r) a b c).val :=
  let z := level r i j
  let hz := level_unit r i j h
  .crossing (point r a b c i z hz) (point r a b c j z hz)
    ((overcrossing_point_iff ..).mpr ⟨h,rfl,rfl⟩)
    (by rw [tangent_point]; exact one_ne_zero) (by rw [tangent_point]; exact one_ne_zero)

theorem feature_lower (i j : Fin 3) (h : i < j) :
    (feature r a b c i j h).event.lower (projection r a b c) = level r i j :=
  congrArg Prod.snd (location_point ..)

theorem feature_upper (i j : Fin 3) (h : i < j) :
    (feature r a b c i j h).event.upper (projection r a b c) = level r i j :=
  congrArg Prod.snd (location_point ..)

private theorem height_deriv (i : Fin 3) (z : ℝ) :
    deriv ((tangle (bias r) a b c).val.surface.heightFunction (.inl i)) z = 1 := by
  have he : (tangle (bias r) a b c).val.surface.heightFunction (.inl i) = id :=
    funext fun x ↦ congrArg Prod.snd (projectedCore_eq r a b c i x)
  rw [he,deriv_id]

theorem occurs_iff (e : Event (tangle (bias r) a b c).val) :
    e.Occurs ↔ ∃ (i j : Fin 3) (h : i < j), e = (feature r a b c i j h).event := by
  constructor
  · intro he
    cases e with
    | coupon u => exact u.elim0
    | minimum p | maximum p =>
      obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
      exact (one_ne_zero ((height_deriv r a b c i z).symm.trans he.2.deriv_eq_zero)).elim
    | crossing p q =>
      obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
      obtain ⟨j,w,hw,rfl⟩ := exists_point r a b c q
      obtain ⟨hij,rfl,rfl⟩ := (overcrossing_point_iff ..).mp he
      exact ⟨i,j,hij,rfl⟩
  · rintro ⟨i,j,h,rfl⟩
    exact (feature r a b c i j h).occurs

theorem isGeneric : (projection r a b c).IsGeneric where
  finite := by
    let F (p : {p : Fin 3 × Fin 3 // p.1 < p.2}) := (feature r a b c p.1.1 p.1.2 p.2).event
    apply (Set.finite_range F).subset
    intro e he
    obtain ⟨i,j,h,rfl⟩ := (occurs_iff r a b c e).mp he
    exact ⟨⟨(i,j),h⟩,rfl⟩
  isolated e f he hf hn := by
    obtain ⟨i,j,h,rfl⟩ := (occurs_iff r a b c e).mp he
    obtain ⟨k,l,g,rfl⟩ := (occurs_iff r a b c f).mp hf
    simp only [feature_lower,feature_upper]
    apply lt_or_gt_of_ne
    intro ht
    have hs : (i.val : ℝ) + j.val = k.val + l.val := by
      cases r <;> norm_num [level,bias] at ht <;> linarith
    have hsum : i.val + j.val = k.val + l.val := by exact_mod_cast hs
    obtain rfl : i = k := by omega
    obtain rfl : j = l := by omega
    exact hn rfl
  critical_extremum p hp := by
    obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
    rw [tangent_point] at hp
    exact (one_ne_zero hp).elim
  min_nondegenerate p hp := by
    obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
    exact (one_ne_zero ((height_deriv r a b c i z).symm.trans hp.2.deriv_eq_zero)).elim
  max_nondegenerate p hp := by
    obtain ⟨i,z,hz,rfl⟩ := exists_point r a b c p
    exact (one_ne_zero ((height_deriv r a b c i z).symm.trans hp.2.deriv_eq_zero)).elim

end

end Turaev94.RibbonGraphs.TriplePoint
