/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainColors

/-!
# Existence of vertical stack representatives

The assembled surface realizes each joined component, retains the compressed old
annuli, and preserves the ordered attachments and morphisms of all coupons.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}

namespace StackAssembly

open Set LateralPlacement
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

private theorem lower_attachments (q : Fin G.surface.coupons) (e : Base) :
    (G.surface.attachmentImages q e).map (compressHeight 0 '' ·) =
      (surface G H).attachmentImages (q.castAdd H.surface.coupons) e := by
  apply List.ext_getElem
  · simp [RibbonSurface.attachmentImages,surface,combinedArity]
  · intro n _ _
    simp only [RibbonSurface.attachmentImages,List.getElem_map,List.getElem_ofFn]
    simp only [surface,lower_coupon_apply,combinedInterval,Fin.addCases_left]
    exact image_image ..

private theorem upper_attachments (q : Fin H.surface.coupons) (e : Base) :
    (H.surface.attachmentImages q e).map (compressHeight (1/2) '' ·) =
      (surface G H).attachmentImages (Fin.natAdd G.surface.coupons q) e := by
  apply List.ext_getElem
  · simp [RibbonSurface.attachmentImages,surface,combinedArity]
  · intro n _ _
    simp only [RibbonSurface.attachmentImages,List.getElem_map,List.getElem_ofFn]
    simp only [surface,upper_coupon_apply,combinedInterval,Fin.addCases_right]
    exact image_image ..

private theorem lower_compressedCoupon (q : Fin G.surface.coupons) :
    CompressedCoupon G (coloredSurface G H) 0 q (q.castAdd H.surface.coupons) where
  orientation := by
    change _ = ((pieces G H).coupon _).orientedSupport
    rw [lower_coupon_apply]; exact (SmoothPatch.compress_orientedSupport ..).symm
  bases e := by
    change _ = ((pieces G H).coupon _).base e
    rw [lower_coupon_apply]; exact (SmoothPatch.compress_base ..).symm
  attachments := lower_attachments G H q
  boundary e := (lower_boundary G H q e).symm
  color := by dsimp only [coloredSurface]; erw [Fin.addCases_left]; exact (cast_heq ..).symm

private theorem upper_compressedCoupon (q : Fin H.surface.coupons) :
    CompressedCoupon H (coloredSurface G H) (1/2) q (Fin.natAdd G.surface.coupons q) where
  orientation := by
    change _ = ((pieces G H).coupon _).orientedSupport
    rw [upper_coupon_apply]; exact (SmoothPatch.compress_orientedSupport ..).symm
  bases e := by
    change _ = ((pieces G H).coupon _).base e
    rw [upper_coupon_apply]; exact (SmoothPatch.compress_base ..).symm
  attachments := upper_attachments G H q
  boundary e := (upper_boundary G H q e).symm
  color := by dsimp only [coloredSurface]; erw [Fin.addCases_right]; exact (cast_heq ..).symm

/-- All geometric and color identifications required of the chosen stack. -/
theorem nonempty_representative : Nonempty (StackedRepresentative G H (coloredSurface G H)) := by
  refine ⟨⟨bandEquiv G H,annulusEquiv G H,finSumFinEquiv,pieces_support G H,?_,?_,?_,?_,?_,?_,
    ?_,?_,lower_compressedCoupon G H,upper_compressedCoupon G H⟩⟩
  · intro A
    change ((pieces G H).band _).orientedSupport = _
    erw [band_apply]; exact (bandOf_spec G H A).orientation
  · intro A
    change ((pieces G H).band _).directedSide = _
    erw [band_apply]; exact (bandOf_spec G H A).direction
  · intro A
    apply (A.val.carriesColor_iff ..).mpr
    change _ = bandColor G H (bandEquiv G H A)
    simp [bandColor]
  · intro A
    change ((pieces G H).annulus _).orientedSupport = _
    erw [annulus_apply]; exact (annulusOf_spec G H A).orientation
  · intro A
    change ((pieces G H).annulus _).directedBoundary = _
    erw [annulus_apply]; exact (annulusOf_spec G H A).direction
  · intro A
    apply (A.val.carriesColor_iff ..).mpr
    change _ = annulusColor G H (annulusEquiv G H (.inr A))
    simp [annulusColor]
  · intro i
    change ((pieces G H).annulus _).orientedSupport = _ ∧ ((pieces G H).annulus _).directedBoundary = _ ∧
      annulusColor G H _ = _
    erw [annulus_apply]
    exact ⟨SmoothPatch.compress_orientedSupport ..,Annulus.compress_directedBoundary ..,by unfold annulusColor; erw [Equiv.symm_apply_apply]; rfl⟩
  · intro i
    change ((pieces G H).annulus _).orientedSupport = _ ∧ ((pieces G H).annulus _).directedBoundary = _ ∧
      annulusColor G H _ = _
    erw [annulus_apply]
    exact ⟨SmoothPatch.compress_orientedSupport ..,Annulus.compress_directedBoundary ..,by unfold annulusColor; erw [Equiv.symm_apply_apply]; rfl⟩

end StackAssembly

/-- Every composable pair of colored ribbon surfaces admits a vertical stack representative. -/
theorem exists_stackedRepresentative (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t) :
    ∃ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L) :=
  ⟨StackAssembly.coloredSurface G H,StackAssembly.nonempty_representative G H⟩

/-- A colored surface represents a ribbon tangle when its coupon family is empty. -/
abbrev ColoredRibbonSurface.CouponFree (G : ColoredRibbonSurface C r s) : Prop :=
  G.surface.coupons = 0

/-- Every representative of the stack of two coupon-free surfaces is coupon-free. -/
theorem couponFree_of_nonempty_stackedRepresentative {G : ColoredRibbonSurface C r s}
    {H : ColoredRibbonSurface C s t} {L : ColoredRibbonSurface C r t}
    (h : Nonempty (StackedRepresentative G H L)) (hG : G.CouponFree) (hH : H.CouponFree) :
    L.CouponFree := by
  obtain ⟨K⟩ := h
  exact (K.coupons_eq_add G H).trans (by rw [hG, hH, Nat.add_zero])

end Turaev94.RibbonGraphs
