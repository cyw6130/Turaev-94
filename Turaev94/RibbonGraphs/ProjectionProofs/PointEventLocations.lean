/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices

/-!
# Marking the distinct locations of point events

At a regular double crossing the overpass and underpass are determined by the
picture location and depth order. A critical point projects to a single branch
when both branches of every crossing have regular height. Opposite second
derivative signs distinguish minima from maxima.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Function Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- The marked picture point of each event in a coupon-free diagram. -/
noncomputable def Event.tangleLocation (free : IsEmpty (Fin G.surface.coupons)) : Event G → ℝ × ℝ
  | .crossing p _ | .minimum p | .maximum p => G.surface.location p
  | .coupon q => (free.false q).elim

private theorem eq_of_critical_location_eq (D : StandardProjection G)
    (reg : ∀ p q, G.surface.Overcrossing p q → (G.surface.tangent p).2 ≠ 0 ∧ (G.surface.tangent q).2 ≠ 0)
    {p q : G.surface.CorePoint} (crit : (G.surface.tangent p).2 = 0)
    (loc : G.surface.location p = G.surface.location q) : p = q := by
  by_contra ne
  rcases lt_or_gt_of_ne (D.separated_depth p q ne loc) with h | h
  · exact (reg p q ⟨loc,h⟩).1 crit
  · exact (reg q p ⟨loc.symm,h⟩).2 crit

theorem Event.tangleLocation_injOn (D : StandardProjection G) (free : IsEmpty (Fin G.surface.coupons))
    (reg : ∀ p q, G.surface.Overcrossing p q → (G.surface.tangent p).2 ≠ 0 ∧ (G.surface.tangent q).2 ≠ 0)
    (mn : ∀ p : G.surface.CorePoint, (Event.minimum p).Occurs →
      0 < deriv (deriv (G.surface.heightFunction p.1)) p.2.val)
    (mx : ∀ p : G.surface.CorePoint, (Event.maximum p).Occurs →
      deriv (deriv (G.surface.heightFunction p.1)) p.2.val < 0) :
    InjOn (Event.tangleLocation free) {e : Event G | e.Occurs} := by
  have minCrit {p : G.surface.CorePoint} (h : (Event.minimum p).Occurs) : (G.surface.tangent p).2 = 0 :=
    (G.surface.deriv_heightFunction p).symm.trans h.2.deriv_eq_zero
  have maxCrit {p : G.surface.CorePoint} (h : (Event.maximum p).Occurs) : (G.surface.tangent p).2 = 0 :=
    (G.surface.deriv_heightFunction p).symm.trans h.2.deriv_eq_zero
  have apart {p q v : G.surface.CorePoint} (hc : G.surface.Overcrossing p q) (hv : (G.surface.tangent v).2 = 0)
      (hl : G.surface.location v = G.surface.location p) : False :=
    (reg p q hc).1 (eq_of_critical_location_eq D reg hv hl ▸ hv)
  intro e he f hf eq
  cases e with
  | coupon q => exact (free.false q).elim
  | crossing p q =>
    cases f with
    | coupon j => exact (free.false j).elim
    | minimum r => exact (apart he (minCrit hf) eq.symm).elim
    | maximum r => exact (apart he (maxCrit hf) eq.symm).elim
    | crossing r v =>
      change G.surface.Overcrossing p q at he
      change G.surface.Overcrossing r v at hf
      change G.surface.location p = G.surface.location r at eq
      have hr := D.double_points p q r he eq.symm
      have hv := D.double_points p q v he (hf.1.symm.trans eq.symm)
      rcases hr with hr | hr <;> subst r <;> rcases hv with hv | hv <;> subst v
      all_goals first | rfl | exact (lt_irrefl _ hf.2).elim | exact (lt_asymm he.2 hf.2).elim
  | minimum p =>
    have same {q : G.surface.CorePoint} := eq_of_critical_location_eq D reg (minCrit he) (q := q)
    cases f with
    | coupon q => exact (free.false q).elim
    | crossing q r => exact (apart hf (minCrit he) eq).elim
    | minimum q => exact congrArg Event.minimum (same eq)
    | maximum q =>
      obtain rfl := same eq
      exact (lt_asymm (mn _ he) (mx _ hf)).elim
  | maximum p =>
    have same {q : G.surface.CorePoint} := eq_of_critical_location_eq D reg (maxCrit he) (q := q)
    cases f with
    | coupon q => exact (free.false q).elim
    | crossing q r => exact (apart hf (maxCrit he) eq).elim
    | maximum q => exact congrArg Event.maximum (same eq)
    | minimum q =>
      obtain rfl := same eq
      exact (lt_asymm (mn _ hf) (mx _ he)).elim

end Turaev94.RibbonGraphs.StandardProjection
