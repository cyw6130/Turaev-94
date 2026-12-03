/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.RibbonFamilyMatching
public import Turaev94.RibbonGraphs.CategoryProofs.ShearTransport
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Transport of one decorated coupon through successive geometric placements

Affine compression and lateral shear both transport the coupon chart, the
two distinguished bases, and the ordered intervals and morphism color.
The composite transport formulas hold for any sequence of placements.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t u v w : List (SignedColor C)} {G : ColoredRibbonSurface C r s}
    {H : ColoredRibbonSurface C t u} {K : ColoredRibbonSurface C v w}

/-- The image equations and label equalities for one coupon under a point and tangent map. -/
structure CouponTransport (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C t u)
    (i : Fin G.surface.coupons) (j : Fin H.surface.coupons)
    (f : Space → Space) (df : Space × Space → Space × Space) : Prop where
  orientation : df '' (G.surface.coupon i).orientedSupport = (H.surface.coupon j).orientedSupport
  bases : ∀ e, f '' (G.surface.coupon i).base e = (H.surface.coupon j).base e
  attachments : ∀ e, (G.surface.attachmentImages i e).map (f '' ·) = H.surface.attachmentImages j e
  boundary : ∀ e, G.surface.couponBoundary G.bandColor i e = H.surface.couponBoundary H.bandColor j e
  color : HEq (G.couponColor i) (H.couponColor j)

theorem CompressedCoupon.transport {a : ℝ} {i j} (h : CompressedCoupon G H a i j) :
    CouponTransport G H i j (compressHeight a) (compressTangent a) :=
  ⟨h.orientation,h.bases,h.attachments,h.boundary,h.color⟩

theorem LateralInclusion.couponTransport {a : ℝ → ℝ} {b n q} (h : LateralInclusion G H a b n q)
    (ha : ContDiff ℝ ∞ a) (i) : CouponTransport G H i (q i) (lateralShift a) (lateralTangent a) := by
  have eq : EqOn (H.surface.coupon (q i)).param (((G.surface.coupon i).toSmoothPatch.shear ha).param) unitSquare :=
    fun _ ↦ h.coupon i _
  refine ⟨?_,fun e ↦ ?_,h.attachments i,h.boundary i,h.color i⟩
  · rw [← SmoothPatch.shear_orientedSupport _ ha]
    exact (SmoothPatch.orientedSupport_eq_of_eqOn eq).symm
  · rw [← SmoothPatch.shear_base _ ha]
    exact (SmoothPatch.base_eq_of_eqOn eq e).symm

theorem CouponTransport.trans {f g : Space → Space} {df dg : Space × Space → Space × Space} {i j k}
    (P : CouponTransport G H i j f df) (Q : CouponTransport H K j k g dg) :
    CouponTransport G K i k (g ∘ f) (dg ∘ df) := by
  refine ⟨(image_comp ..).trans (by rw [P.orientation,Q.orientation]),
    fun e ↦ (image_comp ..).trans (by rw [P.bases,Q.bases]),fun e ↦ ?_,
    fun e ↦ (P.boundary e).trans (Q.boundary e),P.color.trans Q.color⟩
  rw [← Q.attachments,← P.attachments,List.map_map]
  exact List.map_congr_left fun _ _ ↦ image_comp ..

/-- Agreement of the two composite point and tangent maps yields a matching between their outputs. -/
theorem CouponTransport.compare {r' s' : List (SignedColor C)} {N : ColoredRibbonSurface C r' s'}
    {f g : Space → Space} {df dg : Space × Space → Space × Space} {i j k} {F : AmbientIsotopy}
    (P : CouponTransport G H i j f df) (Q : CouponTransport G N i k g dg)
    (hp : EqOn (F.endpoint ∘ f) g slab)
    (ht : ∀ x ∈ slab, ∀ v, F.tangentEndpoint (df (x,v)) = dg (x,v)) :
    CouponTransport H N j k F.endpoint F.tangentEndpoint := by
  have hs : (G.surface.coupon i).support ⊆ slab := fun _ hx ↦ G.surface.in_slab _ (G.surface.coupon_subset i hx)
  have geom {S : Set Space} (hS : S ⊆ (G.surface.coupon i).support) :
      F.endpoint '' (f '' S) = g '' S := by rw [image_image]; exact image_congr (hp.mono (hS.trans hs))
  refine ⟨?_,fun e ↦ ?_,fun e ↦ ?_,fun e ↦ (P.boundary e).symm.trans (Q.boundary e),P.color.symm.trans Q.color⟩
  · rw [← P.orientation,← Q.orientation,image_image]
    apply image_congr
    rintro ⟨x,v⟩ h
    exact ht _ (hs ((G.surface.coupon i).fst_mem_of_mem_orientedSupport h)) _
  · rw [← P.bases,← Q.bases,geom ((G.surface.coupon i).base_subset_support e)]
  · rw [← P.attachments,← Q.attachments,List.map_map]
    apply List.map_congr_left
    intro S h
    apply geom
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp h
    rintro x ⟨z,hz,rfl⟩
    exact (G.surface.coupon i).base_subset_support e ⟨z,⟨(G.surface.interval i e a).left_pos.le.trans hz.1,
      hz.2.trans (G.surface.interval i e a).right_lt_one.le⟩,rfl⟩

end Turaev94.RibbonGraphs

