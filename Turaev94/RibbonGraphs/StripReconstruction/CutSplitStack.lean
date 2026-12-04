/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.StackedRibbonFamilies
import Turaev94.RibbonGraphs.CategoryLaws.RibbonFamilyMatching
import Turaev94.RibbonGraphs.CategoryProofs.StackExistence

/-!
# Reassembling a horizontal cut from its decorated pieces

The union of the colored oriented ribbons and the union of the distinguished
sides identify the joined components. The two families of compressed coupons
identify their ordered attachments and morphisms. These comparisons identify
the isotopy class of a geometric stack with that of the surface being cut.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s u t : List (SignedColor C)} {L : ColoredRibbonSurface C s u}
  {U : ColoredRibbonSurface C u t} {H : ColoredRibbonSurface C s t}

/-- Geometric gluing criterion for a pair of cut surfaces, including closed
components made by joining pieces of the two halves. -/
theorem exists_stack_of_compressed_ribbon_families
    (ribbons : ∀ V, H.orientedRibbons V =
      compressTangent 0 '' L.orientedRibbons V ∪ compressTangent (1/2) '' U.orientedRibbons V)
    (sides : H.surface.ribbonSides =
      compressHeight 0 '' L.surface.ribbonSides ∪ compressHeight (1/2) '' U.surface.ribbonSides)
    (c : Fin L.surface.coupons ⊕ Fin U.surface.coupons ≃ Fin H.surface.coupons)
    (lo : ∀ i, CompressedCoupon L H 0 i (c (.inl i)))
    (hi : ∀ i, CompressedCoupon U H (1/2) i (c (.inr i))) :
    ∃ J : ColoredRibbonSurface C s t, J.isotopyClass = H.isotopyClass ∧
      Nonempty (StackedRepresentative L U J) := by
  obtain ⟨J,⟨S⟩⟩ := exists_stackedRepresentative L U
  let e := S.coupons.symm.trans c
  have cmp {r w : List (SignedColor C)} {A : ColoredRibbonSurface C r w} {a : ℝ}
      {i : Fin A.surface.coupons} {j : Fin J.surface.coupons} {k : Fin H.surface.coupons}
      (P : CompressedCoupon A J a i j) (Q : CompressedCoupon A H a i k) :
      (J.surface.coupon j).orientedSupport = (H.surface.coupon k).orientedSupport ∧
      (∀ b, (J.surface.coupon j).base b = (H.surface.coupon k).base b) ∧
      (∀ b, J.surface.attachmentImages j b = H.surface.attachmentImages k b) ∧
      (∀ b, J.surface.couponBoundary J.bandColor j b = H.surface.couponBoundary H.bandColor k b) ∧
      HEq (J.couponColor j) (H.couponColor k) :=
    ⟨P.orientation.symm.trans Q.orientation,fun b ↦ (P.bases b).symm.trans (Q.bases b),
      fun b ↦ (P.attachments b).symm.trans (Q.attachments b),
      fun b ↦ (P.boundary b).symm.trans (Q.boundary b),P.color.symm.trans Q.color⟩
  have coupons (j : Fin J.surface.coupons) :
      (J.surface.coupon j).orientedSupport = (H.surface.coupon (e j)).orientedSupport ∧
      (∀ b, (J.surface.coupon j).base b = (H.surface.coupon (e j)).base b) ∧
      (∀ b, J.surface.attachmentImages j b = H.surface.attachmentImages (e j) b) ∧
      (∀ b, J.surface.couponBoundary J.bandColor j b = H.surface.couponBoundary H.bandColor (e j) b) ∧
      HEq (J.couponColor j) (H.couponColor (e j)) := by
    obtain ⟨i|i,rfl⟩ := S.coupons.surjective j
    all_goals
      dsimp only [e,Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
    · exact cmp (S.lower_coupon i) (lo i)
    · exact cmp (S.upper_coupon i) (hi i)
  refine ⟨J,AmbientIsotopic.isotopyClass_eq ?_,⟨S⟩⟩
  apply ambientIsotopic_of_ribbon_families (F := AmbientIsotopy.refl) (q := e)
  · intro V
    rw [AmbientIsotopy.tangentEndpoint_refl,image_id,S.orientedRibbons_eq,ribbons]
  · exact (image_id' _).trans (S.ribbonSides_eq.trans sides.symm)
  · refine ⟨fun j ↦ ?_,fun j b ↦ (image_id' _).trans ((coupons j).2.1 b),
      fun j b ↦ ?_,fun j ↦ (coupons j).2.2.2.1,fun j ↦ (coupons j).2.2.2.2⟩
    · rw [AmbientIsotopy.tangentEndpoint_refl,image_id]
      exact (coupons j).1
    · change (J.surface.attachmentImages j b).map (id '' ·) = _
      simp only [image_id]
      exact List.map_id _ |>.trans ((coupons j).2.2.1 b)

end Turaev94.RibbonGraphs
