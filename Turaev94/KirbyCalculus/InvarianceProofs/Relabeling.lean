/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation

/-!
# Surgery projections under relabeling of directed components

Keeping the fixed graph and directed spatial curves, a relabeling and a
positive angular reparametrization carry every completely sliced presentation
to one with the very same drawing. The Kirby sums of these transported
families agree by the induced permutation of color assignments.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory TauCeti

/-- Composition of two positive lifts of smooth circle reparametrizations. -/
def AngularReparametrization.comp (g f : AngularReparametrization) : AngularReparametrization where
  angle := g.angle ∘ f.angle
  smooth := g.smooth.comp f.smooth
  regular t := by
    rw [deriv_comp t (g.smooth.differentiable (by decide) _) (f.smooth.differentiable (by decide) _)]
    exact mul_pos (g.regular _) (f.regular _)
  degree_one t := by simp only [Function.comp_apply, f.degree_one, g.degree_one]

namespace AdjoinedAnnuli

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m n : ℕ}
  {old whole : RibbonGraphs.ColoredRibbonSurface C [] []}

/-- Change the labels of the surgery components of an adjoined family. -/
def relabel (a : AdjoinedAnnuli old whole n) (labels : Fin m ≃ Fin n) : AdjoinedAnnuli old whole m where
  bands := a.bands
  coupons := a.coupons
  annuli := ((Equiv.refl _).sumCongr labels).trans a.annuli
  band_eq := a.band_eq
  band_color := a.band_color
  coupon_eq := a.coupon_eq
  coupon_ports := a.coupon_ports
  coupon_boundary := a.coupon_boundary
  coupon_color := a.coupon_color
  annulus_eq := a.annulus_eq
  annulus_color := a.annulus_color

end AdjoinedAnnuli

namespace ColoredSurgeryProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m n : ℕ}
  {P : SurgeryPair C m} {Q : SurgeryPair C n} (labels : Fin m ≃ Fin n)
  (r : Fin m → AngularReparametrization) (graph : P.graph = Q.graph)
  (curves : ∀ i t, Q.link.curve (labels i) ((r i).angle t) = P.link.curve i t)
  (framings : ∀ i, Q.link.framing (labels i) = P.link.framing i)

/-- Transport a complete presentation back along a relabeling that preserves the
directed curves up to positive reparametrization. The original graph colors and
morphisms, the simultaneous ambient isotopy, and the whole slicing are retained. -/
def ofOrientedReparametrization {color : Fin n → C} (q : ColoredSurgeryProjection Q color) :
    ColoredSurgeryProjection P (color ∘ labels) where
  whole := q.whole
  drawing := q.drawing
  sliced := q.sliced
  ambient := q.ambient
  image := q.image
  transport := graph ▸ q.transport
  retained := q.retained
  match_retained := q.match_retained
  pieces := q.pieces.relabel labels
  reparam i := (q.reparam (labels i)).comp (r i)
  matches_core i t := (q.matches_core (labels i) ((r i).angle t)).trans
    (congrArg (fun p ↦ q.ambient.forward (1,p)) (curves i t))
  matches_framing i := (q.matches_framing (labels i)).trans (framings i)
  matches_color i := q.matches_color (labels i)

variable {K I : Type*} [CommRing K] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- Reparametrizing a colored surgery projection in the positive direction keeps its scalar. -/
@[simp]
theorem value_ofOrientedReparametrization {color : Fin n → C} (q : ColoredSurgeryProjection Q color)
    (F : TuraevColors K C I) :
    (ofOrientedReparametrization labels r graph curves framings q).value F = q.value F := rfl

/-- Transport an entire family indexed by simple color assignments. -/
def reindexFamily (F : TuraevColors K C I)
    (q : (c : Fin n → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) (c : Fin m → I) :
    ColoredSurgeryProjection P (F.obj ∘ c) := by
  have h : ((F.obj ∘ (c ∘ labels.symm)) ∘ labels) = F.obj ∘ c := by
    rw [Function.comp_assoc, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact h ▸ ofOrientedReparametrization labels r graph curves framings (q (c ∘ labels.symm))

/-- The full sum is unchanged for a family transported by oriented reparametrization. -/
theorem kirbySum_reindexFamily [Fintype I] (F : TuraevColors K C I)
    (q : (c : Fin n → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    kirbySum F (reindexFamily labels r graph curves framings F q) = kirbySum F q := by
  classical
  let e := labels.arrowCongr (Equiv.refl I)
  apply Fintype.sum_equiv e
  intro c
  have weight : ∏ j, F.colorDim (e c j) = ∏ i, F.colorDim (c i) := by
    rw [← labels.prod_comp (fun j ↦ F.colorDim (e c j))]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg F.colorDim (congrArg c (labels.symm_apply_apply i))
  rw [weight]
  apply congrArg (_ * ·)
  have cast_value {b d : Fin m → C} (x : ColoredSurgeryProjection P b) (h : b = d) :
      (h ▸ x : ColoredSurgeryProjection P d).value F = x.value F := by cases h; rfl
  unfold reindexFamily
  exact cast_value (ofOrientedReparametrization labels r graph curves framings
    (q (c ∘ labels.symm))) _

end ColoredSurgeryProjection

end Turaev94.KirbyCalculus
