/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnularGraph
public import Turaev94.KirbyCalculus.InvarianceProofs.BlackboardWrithe

/-!
# Standard drawings of blackboard surgery annuli

Radian parameters for the surgery components give coordinates on every
annular core. Ordinary double points, depths and transverse tangents certify
the drawing, including crossings between different components.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection Real Set

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {A : Annulus} {hbb : A.IsBlackboard} {hs : ∀ p ∈ A.support, p.2.2 ∈ Ioo (0 : ℝ) 1} {X : C}

namespace FramedLinkDiagram

/-- Radian angles cover the core of a closed graph consisting of a single annulus. -/
theorem bijective_annulusPoint_singleGraph :
    Function.Bijective (annulusPoint (G := A.singleGraph hbb hs X) (0 : Fin 1)) := by
  refine ⟨annulusPoint_injective _, ?_⟩
  rintro ⟨b|a,t⟩
  · exact b.elim0
  · exact exists_annulusPoint _ _ (congrArg Sum.inr (Subsingleton.elim (α := Fin 1) a 0))

/-- The diagram of a family of blackboard annuli, including its mixed crossings. -/
def annuliProjection {m : ℕ} (L : FramedLinkDiagram m) (G : ColoredRibbonSurface C [] [])
    [IsEmpty (Fin G.surface.bands)] [IsEmpty (Fin G.surface.coupons)]
    (labels : Fin m ≃ Fin G.surface.annuli) (bb : ∀ a, (G.surface.annulus a).IsBlackboard)
    (core : ∀ i t, (G.surface.annulus (labels i)).param (t,1/2) = L.curve i (2 * π * t)) :
    StandardProjection G := by
  let p (t : LinkParameter m) := annulusPoint (G := G) (labels t.1) t.2
  have surj : Function.Surjective p := by
    rintro ⟨b | a,t⟩
    · exact isEmptyElim b
    · obtain ⟨i,rfl⟩ := labels.surjective a
      obtain ⟨u,hu⟩ := exists_annulusPoint (G := G) (labels i) ⟨.inr (labels i),t⟩ rfl
      exact ⟨(i,u),hu⟩
  have spatial (t : LinkParameter m) : G.surface.coreCurve (.inr (labels t.1)) (angleInTurns t.2) =
      L.lifted t := coreCurve_annulusPoint _ L _ (core _) _
  have loc (t) : G.surface.location (p t) = ((L.projected t).re,(L.projected t).im) :=
    congrArg picture (spatial t)
  have dep (t) : G.surface.depthCoord (p t) = -L.depth t.1 t.2 :=
    congrArg (fun v : Space ↦ v.2.1) (spatial t)
  have plane (t u) (h : G.surface.location (p t) = G.surface.location (p u)) :
      L.projected t = L.projected u := by
    rw [loc,loc] at h
    exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have cross (t u) (h : G.surface.Overcrossing (p t) (p u)) : (t,u) ∈ L.crossings := by
    obtain ⟨hx,hy⟩ := h
    rw [dep,dep] at hy
    exact ⟨plane t u hx,neg_lt_neg_iff.mp hy⟩
  have tan (t : LinkParameter m) := tangent_annulusPoint (G := G) _ L t.1 (core _) t.2
  refine {
    frame := isEmptyElim
    flat := isEmptyElim
    disjoint_frames := fun i ↦ isEmptyElim i
    band_blackboard := isEmptyElim
    annulus_blackboard := bb
    coupon_blackboard := isEmptyElim
    regular := ?_
    separated_depth := ?_
    double_points := ?_
    transverse := ?_
    interior_crossings := ?_
    coupon_contacts := fun _ q ↦ isEmptyElim q }
  · intro q
    obtain ⟨t,rfl⟩ := surj q
    rw [show G.surface.tangent (p t) = _ from tan t]
    intro h
    apply L.regular t.1 t.2
    apply Complex.ext
    · exact (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left two_pi_pos.ne'
    · exact (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left two_pi_pos.ne'
  · intro q v hne he hd
    obtain ⟨t,rfl⟩ := surj q
    obtain ⟨u,rfl⟩ := surj v
    apply hne
    apply congrArg p
    apply L.embedded
    exact Prod.ext (congrArg Complex.re (plane t u he)) (Prod.ext ((dep t).symm.trans (hd.trans (dep u)))
      (congrArg Complex.im (plane t u he)))
  · intro q v z hc he
    obtain ⟨t,rfl⟩ := surj q
    obtain ⟨u,rfl⟩ := surj v
    obtain ⟨w,rfl⟩ := surj z
    obtain ⟨hx,hy⟩ := cross t u hc
    have ne : t ≠ u := fun eq ↦ lt_irrefl _ (eq ▸ hy)
    exact (L.double_points _ _ _ ne hx (plane w t he).symm).imp (congrArg p) (congrArg p)
  · intro q v hc
    obtain ⟨t,rfl⟩ := surj q
    obtain ⟨u,rfl⟩ := surj v
    rw [show G.surface.tangent (p t) = _ from tan t, show G.surface.tangent (p u) = _ from tan u]
    have hn := L.transverse _ (cross t u hc)
    apply ne_of_eq_of_ne _ (mul_ne_zero (sq_pos_of_pos two_pi_pos).ne' hn)
    unfold LinkProjection.tangentDet pictureArea
    ring
  · intro q v _
    obtain ⟨t,rfl⟩ := surj q
    obtain ⟨u,rfl⟩ := surj v
    exact ⟨trivial,trivial⟩

/-- The one-component drawing on a single blackboard annulus. -/
def singleAnnulusProjection (L : FramedLinkDiagram 1)
    (core : ∀ t, A.param (t,1/2) = L.curve 0 (2 * π * t)) :
    StandardProjection (A.singleGraph hbb hs X) := by
  letI : IsEmpty (Fin (A.singleGraph hbb hs X).surface.bands) := inferInstanceAs (IsEmpty (Fin 0))
  letI : IsEmpty (Fin (A.singleGraph hbb hs X).surface.coupons) := inferInstanceAs (IsEmpty (Fin 0))
  exact L.annuliProjection _ (Equiv.refl _) (fun _ ↦ hbb) fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ core

end FramedLinkDiagram
end
end Turaev94.KirbyCalculus
