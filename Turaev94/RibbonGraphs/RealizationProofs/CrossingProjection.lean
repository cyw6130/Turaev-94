/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CrossingGeometry

/-!
# Standard and generic projections of elementary crossings

The two branches have nonzero vertical tangent at every parameter. The sign of the
depth parameter determines which of the two points over the unique double point is on top.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Crossing

open CategoryTheory Set StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (d : ℝ) (hd : d ≠ 0) (a b : SignedColor C)

/-- Index of the branch closer to the observer. -/
def overIndex (d : ℝ) : Fin 2 := if 0 < d then 0 else 1

/-- Index of the branch behind the double point. -/
def underIndex (d : ℝ) : Fin 2 := if 0 < d then 1 else 0

theorem overcrossing_iff (p q : (crossingTangle d hd a b).val.surface.CorePoint) :
    (crossingTangle d hd a b).val.surface.Overcrossing p q ↔
      p = center d hd a b (overIndex d) ∧ q = center d hd a b (underIndex d) := by
  have depths (i : Fin 2) := depth_center d hd a b i
  constructor
  · intro h
    have ne : p ≠ q := by rintro rfl; exact (lt_irrefl _ h.2)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := eq_centers_of_location_eq d hd a b ne h.1
    · have lt := h.2
      norm_num [depths] at lt
      simp [overIndex, underIndex, show 0 < d by linarith]
    · have lt := h.2
      norm_num [depths] at lt
      simp [overIndex, underIndex, show ¬0 < d by linarith]
  · rintro ⟨rfl, rfl⟩
    refine ⟨(location_center ..).trans (location_center ..).symm, ?_⟩
    rcases hd.lt_or_gt with h | h
    · simp [overIndex, underIndex, h.not_gt, depths]
      linarith
    · simp [overIndex, underIndex, h, depths]

theorem tangent_height (p : (crossingTangle d hd a b).val.surface.CorePoint) :
    ((crossingTangle d hd a b).val.surface.tangent p).2 = 1 := by
  obtain ⟨i | x, z⟩ := p
  · exact congrArg Prod.snd (tangent_eq d hd a b i z)
  · exact x.elim0

theorem heightFunction_deriv (p : (crossingTangle d hd a b).val.surface.CorePoint) :
    deriv ((crossingTangle d hd a b).val.surface.heightFunction p.1) p.2.val = 1 := by
  obtain ⟨i | x, z⟩ := p
  · change deriv (fun v ↦ ((crossingTangle d hd a b).val.surface.projectedCore (.inl i) v).2)
      z.val = 1
    rw [funext (projectedCore_eq d hd a b i)]
    exact (hasDerivAt_id z.val).deriv
  · exact x.elim0

/-- Either order of the two centers gives a transverse intersection. -/
theorem transverse_centers (i j : Fin 2) (ne : i ≠ j) :
    pictureArea ((crossingTangle d hd a b).val.surface.tangent (center d hd a b i))
      ((crossingTangle d hd a b).val.surface.tangent (center d hd a b j)) ≠ 0 := by
  rw [tangent_center, tangent_center]
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | norm_num [pictureArea]

/-- Projection of the two embedded bands with the signed depth prescribed by the crossing. -/
def projection : StandardProjection (crossingTangle d hd a b).val where
  frame q := q.elim0
  flat q := q.elim0
  disjoint_frames q := q.elim0
  band_blackboard i := by
    intro p _
    change 0 < pictureArea (picture (fderiv ℝ (shiftedParam i _ _) p (1, 0)))
      (picture (fderiv ℝ (shiftedParam i _ _) p (0, 1)))
    erw [shiftedParam_fderiv i (contDiff_crossingHorizontal _) (contDiff_crossingDepth _ _)]
    norm_num [pictureArea, picture, verticalLinear, shiftLinear]
  annulus_blackboard x := x.elim0
  coupon_blackboard q := q.elim0
  regular p h := one_ne_zero ((tangent_height d hd a b p).symm.trans (congrArg Prod.snd h))
  separated_depth p q ne he := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := eq_centers_of_location_eq d hd a b ne he
    all_goals
      norm_num [depth_center]
      intro h
      apply hd
      linarith
  double_points p q r h he := by
    by_cases eq : r = p
    · exact Or.inl eq
    right
    have ne : p ≠ q := by rintro rfl; exact (lt_irrefl _ h.2)
    obtain ⟨hp, hq⟩ | ⟨hp, hq⟩ := eq_centers_of_location_eq d hd a b ne h.1 <;>
      obtain ⟨hr, hp'⟩ | ⟨hr, hp'⟩ := eq_centers_of_location_eq d hd a b eq he
    all_goals first | exact hr.trans hq.symm | exact (eq (hr.trans hp.symm)).elim
  transverse p q h := by
    have ne : p ≠ q := by rintro rfl; exact (lt_irrefl _ h.2)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := eq_centers_of_location_eq d hd a b ne h.1 <;>
      exact transverse_centers d hd a b _ _ (by decide)
  interior_crossings p q h := by
    obtain ⟨rfl, rfl⟩ := (overcrossing_iff d hd a b p q).1 h
    change (1/2 : ℝ) ∈ Ioo 0 1 ∧ (1/2 : ℝ) ∈ Ioo 0 1
    norm_num
  coupon_contacts _ q := q.elim0

/-- The feature with the actual over- and under-parameters in their geometric order. -/
def feature : LocalFeature (crossingTangle d hd a b).val :=
  .crossing _ _ ((overcrossing_iff d hd a b _ _).2 ⟨rfl, rfl⟩)
    ((tangent_height d hd a b _).trans_ne one_ne_zero)
    ((tangent_height d hd a b _).trans_ne one_ne_zero)

theorem event_eq_crossing (e : Event (crossingTangle d hd a b).val) (h : e.Occurs) :
    e = (feature d hd a b).event := by
  cases e with
  | crossing p q =>
    obtain ⟨rfl, rfl⟩ := (overcrossing_iff d hd a b p q).1 h
    rfl
  | minimum p | maximum p =>
    exact (one_ne_zero ((heightFunction_deriv d hd a b p).symm.trans h.2.deriv_eq_zero)).elim
  | coupon q => exact q.elim0

theorem projection_isGeneric : (projection d hd a b).IsGeneric where
  finite := (Set.finite_singleton _).subset fun e h ↦ event_eq_crossing d hd a b e h
  isolated e e' h h' ne := (ne ((event_eq_crossing d hd a b e h).trans
    (event_eq_crossing d hd a b e' h').symm)).elim
  critical_extremum p h := (one_ne_zero ((tangent_height d hd a b p).symm.trans h)).elim
  min_nondegenerate p h :=
    (one_ne_zero ((heightFunction_deriv d hd a b p).symm.trans h.2.deriv_eq_zero)).elim
  max_nondegenerate p h :=
    (one_ne_zero ((heightFunction_deriv d hd a b p).symm.trans h.2.deriv_eq_zero)).elim

end

end Turaev94.RibbonGraphs.Crossing
