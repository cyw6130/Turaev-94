/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ShearTransport

/-!
# Matching a complete set of pieces under one lateral shear

A smooth shear that vanishes on both boundary planes gives an ambient isotopy.
When a lateral inclusion covers every labeled piece, its chart equations
identify the orientations, distinguished bases, and coupon data at the endpoint.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory
open scoped ContDiff

/-- Linear interpolation in the displacement of a boundary-fixing lateral shear. -/
noncomputable def AmbientIsotopy.ofLateralShift {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (h₀ : a 0 = 0) (h₁ : a 1 = 0) : AmbientIsotopy where
  forward p := (p.2.1 + p.1 * a p.2.2.2, p.2.2)
  backward p := (p.2.1 - p.1 * a p.2.2.2, p.2.2)
  smooth := (contDiff_snd.fst.add (contDiff_fst.mul (ha.comp contDiff_snd.snd.snd))).prodMk
    contDiff_snd.snd
  smooth_inv := (contDiff_snd.fst.sub (contDiff_fst.mul (ha.comp contDiff_snd.snd.snd))).prodMk
    contDiff_snd.snd
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv _ _ _ _ := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv _ _ _ _ := Prod.ext (sub_add_cancel ..) rfl
  start _ _ := Prod.ext (by simp) rfl
  fixed _ _ p hz := by
    rcases hz with hz | hz <;> exact Prod.ext (by simp [hz, h₀, h₁]) rfl

theorem AmbientIsotopy.endpoint_ofLateralShift {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (h₀ : a 0 = 0) (h₁ : a 1 = 0) :
    (ofLateralShift ha h₀ h₁).endpoint = lateralShift a := by
  funext p
  exact Prod.ext (by change p.1 + 1 * a p.2.2 = p.1 + a p.2.2; rw [one_mul]) rfl

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u : List (SignedColor C)} {a : ℝ → ℝ}

namespace LateralInclusion

/-- An exhaustive lateral inclusion with boundary-fixing shear matches all decorations. -/
theorem ambientIsotopic {G H : ColoredRibbonSurface C r s}
    {b : Fin G.surface.bands ≃ Fin H.surface.bands}
    {n : Fin G.surface.annuli ≃ Fin H.surface.annuli}
    {q : Fin G.surface.coupons ≃ Fin H.surface.coupons}
    (h : LateralInclusion G H a b n q) (ha : ContDiff ℝ ∞ a) (h₀ : a 0 = 0) (h₁ : a 1 = 0) :
    AmbientIsotopic G H := by
  let I := AmbientIsotopy.ofLateralShift ha h₀ h₁
  have he : I.endpoint = lateralShift a := AmbientIsotopy.endpoint_ofLateralShift ha h₀ h₁
  have ht : I.tangentEndpoint = lateralTangent a := by
    funext x
    simp only [AmbientIsotopy.tangentEndpoint, he, lateralShift_fderiv ha, lateralTangent]
  have oriented (P Q : SmoothPatch) (hQ : EqOn Q.param (lateralShift a ∘ P.param) unitSquare) :
      I.tangentEndpoint '' P.orientedSupport = Q.orientedSupport := by
    rw [ht, ← P.shear_orientedSupport ha]
    exact SmoothPatch.orientedSupport_eq_of_eqOn hQ.symm
  have base (P Q : SmoothPatch) (hQ : EqOn Q.param (lateralShift a ∘ P.param) unitSquare) (d : Base) :
      I.endpoint '' P.base d = Q.base d := by
    rw [he, ← P.shear_base ha d]
    exact SmoothPatch.base_eq_of_eqOn hQ.symm d
  refine ⟨I, ⟨{
    bands := b, annuli := n, coupons := q
    band_surface := fun i ↦ oriented _ _ (fun _ ↦ h.band i _)
    band_bases := fun i ↦ ⟨Equiv.refl _, (h.start i).symm, base _ _ (fun _ ↦ h.band i _)⟩
    band_color := fun i ↦ (h.band_color i).symm
    annulus_surface := fun i ↦ oriented _ _ (fun _ ↦ h.annulus i _)
    annulus_direction := fun i ↦ ?_
    annulus_color := fun i ↦ (h.annulus_color i).symm
    coupon_surface := fun i ↦ oriented _ _ (fun _ ↦ h.coupon i _)
    coupon_bases := fun i ↦ base _ _ (fun _ ↦ h.coupon i _)
    coupon_attachments := fun i e ↦ he ▸ h.attachments i e
    coupon_boundary := h.boundary
    coupon_color := h.color }⟩⟩
  unfold Annulus.directedBoundary
  rw [h.direction]
  exact base _ _ (fun _ ↦ h.annulus i _) _

/-- Compare classes over propositionally equal boundary words without choosing transports. -/
theorem isotopyClass_heq {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C t u}
    (hr : r = t) (hs : s = u)
    {b : Fin G.surface.bands ≃ Fin H.surface.bands}
    {n : Fin G.surface.annuli ≃ Fin H.surface.annuli}
    {q : Fin G.surface.coupons ≃ Fin H.surface.coupons}
    (h : LateralInclusion G H a b n q) (ha : ContDiff ℝ ∞ a) (h₀ : a 0 = 0) (h₁ : a 1 = 0) :
    HEq G.isotopyClass H.isotopyClass := by
  subst t u
  exact heq_of_eq (h.ambientIsotopic ha h₀ h₁).isotopyClass_eq

end LateralInclusion

end Turaev94.RibbonGraphs

