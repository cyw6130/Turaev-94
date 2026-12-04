/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation

/-!
# Pullback of surgery projections under simultaneous ambient transport

Compose the graph transport chart by chart. The same slicing then gives the
scalar and the entire Kirby sum for the original pair.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs TauCeti

/-- Pointwise composition of two smooth paths of ambient diffeomorphisms. -/
def SpaceIsotopy.trans (I J : SpaceIsotopy) : SpaceIsotopy where
  forward u := J.forward (u.1,I.forward u)
  backward u := I.backward (u.1,J.backward u)
  smooth := J.smooth.comp (contDiff_fst.prodMk I.smooth)
  smooth_inv := I.smooth_inv.comp (contDiff_fst.prodMk J.smooth_inv)
  left_inv t ht p := by rw [J.left_inv t ht, I.left_inv t ht]
  right_inv t ht p := by rw [I.right_inv t ht, J.right_inv t ht]
  start p := by rw [I.start,J.start]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m : ℕ}

/-- Successive transports with the original chart parameters compose on the parameter square. -/
def ColoredReplacement.compMap {G H R : ColoredRibbonSurface C [] []} {f g : Space → Space}
    (h : ColoredReplacement (fun x y ↦ y = f x) G H)
    (j : ColoredReplacement (fun x y ↦ y = g x) H R) :
    ColoredReplacement (fun x y ↦ y = g (f x)) G R where
  bands := h.bands.trans j.bands
  annuli := h.annuli.trans j.annuli
  coupons := h.coupons.trans j.coupons
  band_patch b u hu := (j.band_patch _ u hu).trans (congrArg g (h.band_patch b u hu))
  band_direction b := (h.band_direction b).trans (j.band_direction _)
  band_color b := (h.band_color b).trans (j.band_color _)
  annulus_patch a u hu := (j.annulus_patch _ u hu).trans (congrArg g (h.annulus_patch a u hu))
  annulus_direction a := (h.annulus_direction a).trans (j.annulus_direction _)
  annulus_color a := (h.annulus_color a).trans (j.annulus_color _)
  coupon_patch q u hu := (j.coupon_patch _ u hu).trans (congrArg g (h.coupon_patch q u hu))
  coupon_boundary q e := (h.coupon_boundary q e).trans (j.coupon_boundary _ e)
  coupon_color q := (h.coupon_color q).trans (j.coupon_color _)

namespace ColoredSurgeryProjection

variable {P Q : SurgeryPair C m} (J : SpaceIsotopy)
  (graph : ColoredReplacement (fun x y ↦ y = J.forward (1,x)) P.graph Q.graph)
  (curve : ∀ i t, Q.link.curve i t = J.forward (1,P.link.curve i t))
  (framing : ∀ i, Q.link.framing i = P.link.framing i)

/-- Use a projection of a moved pair for the original pair when the ambient motion
transports the parametrized components and graph simultaneously. -/
def ofSpaceIsotopy {color : Fin m → C} (q : ColoredSurgeryProjection Q color) :
    ColoredSurgeryProjection P color where
  whole := q.whole
  drawing := q.drawing
  sliced := q.sliced
  ambient := J.trans q.ambient
  image := q.image
  transport := graph.compMap q.transport
  retained := q.retained
  match_retained := q.match_retained
  pieces := q.pieces
  reparam := q.reparam
  matches_core i t := (q.matches_core i t).trans (congrArg (fun x ↦ q.ambient.forward (1,x)) (curve i t))
  matches_framing i := (q.matches_framing i).trans (framing i)
  matches_color := q.matches_color

variable {K I : Type*} [CommRing K] [BraidedCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

@[simp]
theorem value_ofSpaceIsotopy {color : Fin m → C} (q : ColoredSurgeryProjection Q color)
    (F : TuraevColors K C I) : (q.ofSpaceIsotopy J graph curve framing).value F = q.value F := rfl

@[simp]
theorem kirbySum_ofSpaceIsotopy [Fintype I] (F : TuraevColors K C I)
    (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    kirbySum F (fun c ↦ (q c).ofSpaceIsotopy J graph curve framing) = kirbySum F q := rfl

end ColoredSurgeryProjection

end Turaev94.KirbyCalculus
