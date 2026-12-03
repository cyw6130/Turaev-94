/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainAttachments
public import Turaev94.RibbonGraphs.CategoryProofs.ChainSlab

/-!
# The smooth ribbon surface of a vertical stack

The local smoothness and collars depend only on the stacked support. The
continuous transverse field is positive in every chart, including at the
periodic cut, by the oriented support of its component.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StackAssembly

open Set CategoryTheory MonoidalCategory LateralPlacement
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

/-- The embedded uncolored stack, including all surviving incidences. -/
noncomputable def surface : RibbonSurface r.length t.length where
  toRibbonPieces := pieces G H
  arity := combinedArity G.surface H.surface
  ends := ends G H
  interval := combinedInterval G.surface H.surface
  ordered := combinedInterval_ordered G.surface H.surface
  base_eq b a := by rw [band_base]; cases ends G H (b,a) <;> rfl
  disjoint_bands := distinct_bands G H
  disjoint_annuli := distinct_annuli G H
  disjoint_coupons := distinct_coupons G H
  band_annulus := band_annulus G H
  coupon_annulus := coupon_annulus G H
  band_coupon := band_coupon G H
  in_slab := by rw [pieces_support]; exact fun _ h ↦ stackedSupport_in_slab _ _ h
  smooth_seams := by rw [pieces_support]; exact stackedSupport_locally_regular _ _
  collars := by rw [pieces_support]; exact stackedSupport_outer_collars _ _
  orientation := by
    obtain ⟨v,hv⟩ := exists_stackOrientation G H
    refine ⟨v,by rw [pieces_support]; exact hv.continuous,?_,?_,?_,by rw [pieces_support]; exact hv.boundary⟩
    · intro i
      obtain ⟨A,rfl⟩ := (bandEquiv G H).surjective i
      rw [band_apply]
      intro p hp
      apply ((bandOf G H A).toRectangle.mem_orientedSupport_iff hp _).mp
      rw [(bandOf_spec ..).orientation]
      exact hv.joined _ _ ((bandOf_spec G H A).support ▸ mem_image_of_mem _ hp)
    · intro i
      obtain ⟨i,rfl⟩ := (annulusEquiv G H).surjective i
      rw [annulus_apply]
      obtain (a|a)|A := i
      · exact hv.lowerAnnulus a
      · exact hv.upperAnnulus a
      · intro p hp
        apply ((annulusOf G H (.inr A)).mem_orientedSupport_iff hp _).mp
        rw [(annulusOf_spec ..).orientation]
        exact hv.joined _ _ ((annulusOf_spec G H A).support ▸ mem_image_of_mem _ hp)
    · intro q
      induction q using Fin.addCases with
      | left q => rw [lower_coupon_apply]; exact hv.lowerCoupon q
      | right q => rw [upper_coupon_apply]; exact hv.upperCoupon q

end Turaev94.RibbonGraphs.StackAssembly
