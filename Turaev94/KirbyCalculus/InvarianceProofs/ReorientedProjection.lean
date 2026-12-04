/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ReorientedDrawing

/-!
# Transporting projections along an unoriented presentation

A decreasing change of parameter reverses the corresponding directed annulus.
Conjugation by angular reflection preserves degree one. Every complete slicing
of the resulting drawing still realizes the prescribed framings.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection Real

/-- Conjugate a positive smooth change of angular parameter by reflection. -/
def AngularReparametrization.reflect (r : AngularReparametrization) : AngularReparametrization where
  angle t := -r.angle (-t)
  smooth := (r.smooth.comp contDiff_neg).neg
  regular t := by
    have h := (((r.smooth.differentiable (by decide) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg).deriv
    rw [show deriv (fun x ↦ -r.angle (-x)) t = -(deriv r.angle (-t) * -1) from h]
    simpa only [mul_neg_one, neg_neg] using r.regular (-t)
  degree_one t := by
    have h := r.degree_one (-t - 2 * π)
    rw [sub_add_cancel] at h
    rw [neg_add, ← sub_eq_add_neg]
    linarith

namespace ColoredSurgeryProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m n : ℕ}
  {P : SurgeryPair C m} {Q : SurgeryPair C n} {color : Fin n → C}
  (q : ColoredSurgeryProjection Q color)

/-- Reverse only the designated surgery annuli, leaving the old graph directed. -/
def annulusReversals (rev : Fin n → Bool) (a : Fin q.whole.surface.annuli) : Bool :=
  (q.pieces.annuli.symm a).elim (fun _ ↦ false) rev

/-- Replace the surgery colors specified by their component numbers. -/
def annulusColors (paint : Fin n → C) (a : Fin q.whole.surface.annuli) : C :=
  (q.pieces.annuli.symm a).elim (fun _ ↦ q.whole.annulusColor a) paint

/-- The same spatial drawing represents the reparametrized pair once its indicated
annuli are reversed and recolored. Any complete slicing can be used. -/
def ofUnorientedReparametrization (labels : Fin m ≃ Fin n) (rev : Fin n → Bool)
    (r : Fin m → AngularReparametrization) (graph : P.graph = Q.graph)
    (curves : ∀ i t, Q.link.curve (labels i) (if rev (labels i) then -((r i).angle t) else (r i).angle t) =
      P.link.curve i t)
    (framings : ∀ i, Q.link.framing (labels i) = P.link.framing i)
    (paint : Fin n → C)
    (d : (q.drawing.changeAnnuli (q.annulusReversals rev) (q.annulusColors paint)).SlicedProjection) :
    ColoredSurgeryProjection P (paint ∘ labels) where
  whole := q.whole.changeAnnuli (q.annulusReversals rev) (q.annulusColors paint)
  drawing := q.drawing.changeAnnuli _ _
  sliced := d
  ambient := q.ambient
  image := q.image
  transport := graph ▸ q.transport
  retained := q.retained
  match_retained := q.match_retained
  pieces := {
    bands := q.pieces.bands
    coupons := q.pieces.coupons
    annuli := ((Equiv.refl _).sumCongr labels).trans q.pieces.annuli
    band_eq := q.pieces.band_eq
    band_color := q.pieces.band_color
    coupon_eq := q.pieces.coupon_eq
    coupon_ports := q.pieces.coupon_ports
    coupon_boundary := by
      intro k e
      rw [q.pieces.coupon_boundary k e]
      cases e <;> rfl
    coupon_color := q.pieces.coupon_color
    annulus_eq := by
      intro a
      rw [q.pieces.annulus_eq a]
      change q.whole.surface.annulus (q.pieces.annuli (.inl a)) =
        (q.whole.changeAnnuli (q.annulusReversals rev) (q.annulusColors paint)).surface.annulus
          (q.pieces.annuli (.inl a))
      simp [annulusReversals, ColoredRibbonSurface.changeAnnuli, RibbonSurface.reverseAnnuli]
    annulus_color := by
      intro a
      change _ = q.annulusColors paint (q.pieces.annuli (.inl a))
      simpa only [annulusColors, Equiv.symm_apply_apply, Sum.elim_inl] using q.pieces.annulus_color a }
  reparam i := (if rev (labels i) then (q.reparam (labels i)).reflect else q.reparam (labels i)).comp (r i)
  matches_core := by
    intro i t
    rw [← curves i t, ← q.matches_core]
    let j := labels i
    let A := q.whole.surface.annulus (q.pieces.annuli (.inr j))
    change A.param ((if A.increasing ^^ q.annulusReversals rev (q.pieces.annuli (.inr j)) then _ else _) /
      (2 * π), 1 / 2) = A.param ((if A.increasing then _ else _) / (2 * π), 1 / 2)
    simp only [annulusReversals, Equiv.symm_apply_apply, Sum.elim_inr]
    cases h : rev j <;> cases h' : A.increasing <;>
      simp [j, A] at h h' <;>
      simp_all [j, A, AngularReparametrization.comp, AngularReparametrization.reflect]
  matches_framing i := (annulusWrithe_changeAnnuli _ _ q.sliced d _).trans
    ((q.matches_framing (labels i)).trans (framings i))
  matches_color i := by
    change q.annulusColors paint (q.pieces.annuli (.inr (labels i))) = paint (labels i)
    simp only [annulusColors, Equiv.symm_apply_apply, Sum.elim_inr]

end ColoredSurgeryProjection
end Turaev94.KirbyCalculus
