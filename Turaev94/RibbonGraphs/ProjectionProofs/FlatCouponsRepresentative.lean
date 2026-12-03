/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardMovedSurface
public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsFrames
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# An isotopic colored representative with flat coupons

Transporting a presentation along the collar-fixing flattening isotopy preserves its
quotient class. The transported chart agrees with the flat model on the entire closed
square, hence also in its first derivative at the edges and corners.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory

namespace ColoredRibbonSurface

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t) (I : AmbientIsotopy)

/-- Keep the object and morphism colors of every marked piece in the moved presentation. -/
noncomputable def moved (hI : I.FixesCollars) : ColoredRibbonSurface C s t where
  surface := G.surface.moved I hI
  bandColor := G.bandColor
  annulusColor := G.annulusColor
  input_colors := G.input_colors
  output_colors := G.output_colors
  couponColor := G.couponColor

/-- The differential transports each oriented support, and the endpoint matches the
same directed bases and ordered attachments on both presentations. -/
noncomputable def matching_moved (hI : I.FixesCollars) : ColoredMatching I G (G.moved I hI) where
  bands := Equiv.refl _
  annuli := Equiv.refl _
  coupons := Equiv.refl _
  band_surface b := (G.surface.band b).toSmoothPatch.moved_orientedSupport I (G.surface.band_support_subset_slab b)
  band_bases b := ⟨Equiv.refl _,rfl, fun e ↦
    ((G.surface.band b).toSmoothPatch.moved_base I (G.surface.band_support_subset_slab b) e).symm⟩
  band_color _ := rfl
  annulus_surface a := (G.surface.annulus a).toSmoothPatch.moved_orientedSupport I (G.surface.annulus_support_subset_slab a)
  annulus_direction a := ((G.surface.annulus a).toSmoothPatch.moved_base I (G.surface.annulus_support_subset_slab a) _).symm
  annulus_color _ := rfl
  coupon_surface q := (G.surface.coupon q).toSmoothPatch.moved_orientedSupport I (G.surface.coupon_support_subset_slab q)
  coupon_bases q e := ((G.surface.coupon q).toSmoothPatch.moved_base I (G.surface.coupon_support_subset_slab q) e).symm
  coupon_attachments q e := by
    unfold RibbonSurface.attachmentImages
    rw [List.map_ofFn]
    congr 1
    funext i
    exact image_image I.endpoint (fun x ↦ (G.surface.coupon q).param (x,e.coordinate)) _
  coupon_boundary q e := by
    unfold RibbonSurface.couponBoundary
    apply congrArg List.ofFn
    funext i
    cases e <;> rfl
  coupon_color _ := HEq.rfl

theorem moved_isotopyClass (hI : I.FixesCollars) : (G.moved I hI).isotopyClass = G.isotopyClass :=
  ((G.isotopyClass_eq_iff _).mpr ⟨I,⟨G.matching_moved I hI⟩⟩).symm

end ColoredRibbonSurface

private theorem flat_of_param_eq {P Q : Coupon} {F : CouponFrame}
    (h : EqOn P.param Q.param unitSquare) (hf : F.Realizes Q) (hb : Q.IsBlackboard) :
    F.Realizes P ∧ P.IsBlackboard := by
  refine ⟨⟨h.image_eq.trans hf.1,fun e ↦ ?_⟩,fun p hp ↦ ?_⟩
  · have bases : EqOn (fun u ↦ P.param (u,e.coordinate)) (fun u ↦ Q.param (u,e.coordinate)) (Icc 0 1) :=
      fun _ hu ↦ h ⟨hu,by cases e <;> norm_num [Base.coordinate]⟩
    exact bases.image_eq.trans (hf.2 e)
  · have ud : UniqueDiffOn ℝ unitSquare := UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one
    have df := fderivWithin_congr' (𝕜 := ℝ) h hp
    rw [fderivWithin_eq_fderiv (ud _ hp) (P.smooth.differentiable (by decide) _),
      fderivWithin_eq_fderiv (ud _ hp) (Q.smooth.differentiable (by decide) _)] at df
    rw [df]
    exact hb p hp

/-- Every colored graph admits an isotopic representative with actual flat blackboard
coupons, disjoint projected frames and pairwise disjoint coupon height intervals. -/
theorem ColoredRibbonSurface.exists_flat_coupon_representative {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t) :
    ∃ (H : ColoredRibbonSurface C s t) (F : Fin H.surface.coupons → CouponFrame),
      H.isotopyClass = G.isotopyClass ∧ (∀ q, (F q).Realizes (H.surface.coupon q) ∧
        (H.surface.coupon q).IsBlackboard) ∧ Pairwise (fun i j ↦ Disjoint (F i).rectangle (F j).rectangle) ∧
      Pairwise (fun i j ↦ Disjoint (Icc (F i).bottom (F i).top) (Icc (F j).bottom (F j).top)) := by
  obtain ⟨I,Q,F,flat,disjoint,δ,pos,_,fix⟩ := G.surface.exists_flat_coupon_frames
  have hI : I.FixesCollars := ⟨δ,pos,fix 1 ⟨zero_le_one,le_rfl⟩⟩
  refine ⟨G.moved I hI,F,G.moved_isotopyClass I hI,fun q ↦ flat_of_param_eq
    (P := ((G.moved I hI).surface.coupon q)) (fun _ hp ↦ (flat q).2.2 _ hp) (flat q).1 (flat q).2.1,
    fun i j ne ↦ disjoint_left.mpr (fun _ hx hy ↦ disjoint_left.mp (disjoint ne) hx.2 hy.2),disjoint⟩

end Turaev94.RibbonGraphs
