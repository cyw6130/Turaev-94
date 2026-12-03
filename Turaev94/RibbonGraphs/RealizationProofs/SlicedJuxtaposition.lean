/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedInclusion

/-!
# Standard projections of side-by-side diagrams

The two separated picture regions exclude new double points and coupon contacts.
On a single side the common shear preserves immersion and transverse intersections.
Choosing shifts constant over the coupon heights supplies flat frames for both
families in the combined projection.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection RibbonSurface
open scoped ContDiff

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v r z : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {J : ColoredRibbonSurface C r z}

namespace LateralInclusion

variable {a : ℝ → ℝ} {i j k} (I : LateralInclusion G J a i j k)

include I in
theorem coupon_pictures_disjoint (D : StandardProjection G) {p q : Fin G.surface.coupons} (hne : p ≠ q) :
    Disjoint (picture '' (J.surface.coupon (k p)).support) (picture '' (J.surface.coupon (k q)).support) := by
  rw [I.coupon_support,I.coupon_support,disjoint_left]
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩ ⟨_,⟨w,hw,rfl⟩,he⟩
  have h := picture_lateralShift_eq_iff.mp he
  have hv' := mem_image_of_mem picture hv
  have hw' := mem_image_of_mem picture hw
  rw [CouponFrame.picture_support (D.flat p)] at hv'
  rw [CouponFrame.picture_support (D.flat q),h] at hw'
  exact disjoint_left.mp (D.disjoint_frames hne) hv' hw'

end LateralInclusion

namespace Juxtaposition

variable {K : ColoredRibbonSurface C (s++u) (t++v)} (T : Juxtaposition G H K)

include T

private theorem cross_disjoint {A B : Set Space} (ha : A ⊆ G.surface.support) (hb : B ⊆ H.surface.support) :
    Disjoint (picture '' (lateralShift T.placement.leftShift '' A))
      (picture '' (lateralShift T.placement.rightShift '' B)) := by
  rw [disjoint_left]
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩ ⟨_,⟨w,hw,rfl⟩,he⟩
  exact T.placement.pictures_ne (ha hv) (hb hw) he.symm

private theorem disjoint_coupons (D : StandardProjection G) (E : StandardProjection H) :
    Pairwise (fun p q ↦ Disjoint (picture '' (K.surface.coupon p).support)
      (picture '' (K.surface.coupon q).support)) := by
  intro p q h
  obtain ⟨p|p,rfl⟩ := T.coupons.surjective p <;> obtain ⟨q|q,rfl⟩ := T.coupons.surjective q
  · exact T.left.coupon_pictures_disjoint D (fun e ↦ h (e ▸ rfl))
  · erw [T.left.coupon_support p,T.right.coupon_support q]
    exact T.cross_disjoint (G.surface.toRibbonPieces.coupon_subset p) (H.surface.toRibbonPieces.coupon_subset q)
  · erw [T.right.coupon_support p,T.left.coupon_support q]
    exact (T.cross_disjoint (G.surface.toRibbonPieces.coupon_subset q) (H.surface.toRibbonPieces.coupon_subset p)).symm
  · exact T.right.coupon_pictures_disjoint E (fun e ↦ h (e ▸ rfl))

private theorem contacts (D : StandardProjection G) (E : StandardProjection H)
    (p : K.surface.CorePoint) (q : Fin K.surface.coupons) :
    K.surface.location p ∈ picture '' (K.surface.coupon q).support ↔ K.surface.AttachedAt p q := by
  refine ⟨?_,fun h ↦ mem_image_of_mem picture ((K.surface.coreCurve_mem_coupon_iff p q).mpr h)⟩
  intro h
  rcases T.point_cases p with ⟨x,rfl⟩|⟨x,rfl⟩ <;> obtain ⟨i|i,rfl⟩ := T.coupons.surjective q
  · exact T.left.contact_of_picture (D := D) x i h
  · erw [T.right.coupon_support i] at h
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := h
    change picture _ = picture (K.surface.coreCurve _ _) at he
    erw [T.left.coreCurve_point x] at he
    exact (T.placement.pictures_ne (G.surface.coreCurve_mem_support x) (H.surface.toRibbonPieces.coupon_subset i hw) he.symm).elim
  · erw [T.left.coupon_support i] at h
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := h
    change picture _ = picture (K.surface.coreCurve _ _) at he
    erw [T.right.coreCurve_point x] at he
    exact (T.placement.pictures_ne (G.surface.toRibbonPieces.coupon_subset i hw) (H.surface.coreCurve_mem_support x) he).elim
  · exact T.right.contact_of_picture (D := E) x i h

/-- A juxtaposition whose sheared pieces have flat coupons and blackboard orientation
inherits every other standard-position property from its two inputs. -/
def projection (D : StandardProjection G) (E : StandardProjection H)
    (frame : Fin K.surface.coupons → CouponFrame) (flat : ∀ q, (frame q).Realizes (K.surface.coupon q))
    (bb : ∀ b, (K.surface.band b).IsBlackboard) (ba : ∀ b, (K.surface.annulus b).IsBlackboard)
    (bc : ∀ b, (K.surface.coupon b).IsBlackboard) : StandardProjection K where
  frame := frame
  flat := flat
  disjoint_frames p q h := by
    change Disjoint (frame p).rectangle (frame q).rectangle
    rw [← CouponFrame.picture_support (flat p),← CouponFrame.picture_support (flat q)]
    exact T.disjoint_coupons D E h
  band_blackboard := bb
  annulus_blackboard := ba
  coupon_blackboard := bc
  regular p := by
    rcases T.point_cases p with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact T.left.regular_map T.placement.left_smooth D x
    · exact T.right.regular_map T.placement.right_smooth E x
  separated_depth p q ne eq hd := by
    apply ne
    apply K.surface.coreCurve_injective
    have hx := congrArg Prod.fst eq
    have hz := congrArg Prod.snd eq
    exact Prod.ext hx (Prod.ext hd hz)
  double_points p q r h e := by
    rcases T.crossing_cases h with ⟨x,y,rfl,rfl,h'⟩|⟨x,y,rfl,rfl,h'⟩ <;>
      rcases T.point_cases r with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact (D.double_points x y w h' ((T.left.location_eq_iff w x).mp e)).imp
        (congrArg T.leftPoint) (congrArg T.leftPoint)
    · exact (T.location_ne x w e.symm).elim
    · exact (T.location_ne w x e).elim
    · exact (E.double_points x y w h' ((T.right.location_eq_iff w x).mp e)).imp
        (congrArg T.rightPoint) (congrArg T.rightPoint)
  transverse p q h := by
    rcases T.crossing_cases h with ⟨x,y,rfl,rfl,h'⟩|⟨x,y,rfl,rfl,h'⟩
    · exact (T.left.tangent_area T.placement.left_smooth x y (congrArg Prod.snd h'.1)).trans_ne (D.transverse _ _ h')
    · exact (T.right.tangent_area T.placement.right_smooth x y (congrArg Prod.snd h'.1)).trans_ne (E.transverse _ _ h')
  interior_crossings p q h := by
    rcases T.crossing_cases h with ⟨x,y,rfl,rfl,h'⟩|⟨x,y,rfl,rfl,h'⟩
    · obtain ⟨hx,hy⟩ := D.interior_crossings x y h'
      exact ⟨LateralInclusion.interior_map_iff _ |>.mpr hx,LateralInclusion.interior_map_iff _ |>.mpr hy⟩
    · obtain ⟨hx,hy⟩ := E.interior_crossings x y h'
      exact ⟨LateralInclusion.interior_map_iff _ |>.mpr hx,LateralInclusion.interior_map_iff _ |>.mpr hy⟩
  coupon_contacts p q := by
    rw [← CouponFrame.picture_support (flat q)]
    exact T.contacts D E p q

end Juxtaposition

namespace LateralPlacement

variable (P : LateralPlacement G.surface H.surface)

/-- The actual union of two standard diagrams admits a standard projection when the
two coupon families are translated by constants on their full height intervals. -/
def projection (D : StandardProjection G) (E : StandardProjection H) (L R : ℝ)
    (hl : ∀ q, ((D.frame q).translate L).Realizes ((G.surface.coupon q).shear P.left_smooth))
    (hr : ∀ q, ((E.frame q).translate R).Realizes ((H.surface.coupon q).shear P.right_smooth)) :
    StandardProjection P.coloredSurface := by
  apply P.juxtaposition.projection D E (Fin.addCases (fun q ↦ (D.frame q).translate L) (fun q ↦ (E.frame q).translate R))
  · intro q
    induction q using Fin.addCases <;> simp only [coloredSurface,coloredBase,RibbonSurface.reindexBoundary,
      surface,combinedPieces,Fin.addCases_left,Fin.addCases_right] <;> first | apply hl | apply hr
  · intro b
    change (P.combinedPieces.band b).IsBlackboard
    induction b using Fin.addCases with
    | left b =>
      simp only [combinedPieces,Fin.addCases_left]
      exact SmoothPatch.isBlackboard_shear (D.band_blackboard b) P.left_smooth
    | right b =>
      simp only [combinedPieces,Fin.addCases_right]
      exact SmoothPatch.isBlackboard_shear (E.band_blackboard b) P.right_smooth
  · intro b
    change (P.combinedPieces.annulus b).IsBlackboard
    induction b using Fin.addCases with
    | left b =>
      simp only [combinedPieces,Fin.addCases_left]
      exact SmoothPatch.isBlackboard_shear (D.annulus_blackboard b) P.left_smooth
    | right b =>
      simp only [combinedPieces,Fin.addCases_right]
      exact SmoothPatch.isBlackboard_shear (E.annulus_blackboard b) P.right_smooth
  · intro b
    change (P.combinedPieces.coupon b).IsBlackboard
    induction b using Fin.addCases with
    | left b =>
      simp only [combinedPieces,Fin.addCases_left]
      exact SmoothPatch.isBlackboard_shear (D.coupon_blackboard b) P.left_smooth
    | right b =>
      simp only [combinedPieces,Fin.addCases_right]
      exact SmoothPatch.isBlackboard_shear (E.coupon_blackboard b) P.right_smooth

end LateralPlacement

theorem exists_standard_juxtaposition (D : StandardProjection G) (E : StandardProjection H) :
    ∃ K, IsJuxtaposition G H K ∧ Nonempty (StandardProjection K) := by
  obtain ⟨P,L,R,hl,hr⟩ := exists_coupon_preserving_placement D E
  exact ⟨P.coloredSurface,⟨P.juxtaposition⟩,⟨P.projection D E L R hl hr⟩⟩

end

end Turaev94.RibbonGraphs
