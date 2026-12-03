/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.ShearedIsotopy
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Transporting one side of a juxtaposition

On the moving side the ambient endpoint agrees with the conjugated input
motion. This agreement transports the signed orientation, both band bases,
the directed annular boundary, and each individual ordered coupon interval.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory MonoidalCategory
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u : List (SignedColor C)}
  {G H : ColoredRibbonSurface C r s} {L N : ColoredRibbonSurface C t u}
  {a : ℝ → ℝ} {iB iA iC jB jA jC}
  (A : LateralInclusion G L a iB iA iC) (B : LateralInclusion H N a jB jA jC)
  {I M : AmbientIsotopy} (m : ColoredMatching I G H) (ha : ContDiff ℝ ∞ a)
  (agree : ∀ x ∈ G.surface.support, M.endpoint =ᶠ[𝓝[slab] (lateralShift a x)] (I.inShear ha).endpoint)

include agree in
private theorem transport_image {S : Set Space} (hS : S ⊆ G.surface.support) :
    M.endpoint '' (lateralShift a '' S) = lateralShift a '' (I.endpoint '' S) := by
  rw [image_image,image_image]
  apply image_congr
  intro x hx
  have hs : lateralShift a x ∈ slab := G.surface.in_slab x (hS hx)
  exact ((agree x (hS hx)).eq_of_nhdsWithin hs).trans (I.forward_inShear ha 1 x)

include agree in
private theorem transport_oriented (P Q U V : SmoothPatch)
    (hU : EqOn U.param (lateralShift a ∘ P.param) unitSquare)
    (hV : EqOn V.param (lateralShift a ∘ Q.param) unitSquare)
    (hP : P.support ⊆ G.surface.support) (h : I.tangentEndpoint '' P.orientedSupport = Q.orientedSupport) :
    M.tangentEndpoint '' U.orientedSupport = V.orientedSupport := by
  have he : M.tangentEndpoint '' (lateralTangent a '' P.orientedSupport) =
      lateralTangent a '' (I.tangentEndpoint '' P.orientedSupport) := by
    rw [image_image,image_image]
    apply image_congr
    rintro ⟨x,w⟩ ⟨p,hp,rfl,_⟩
    have hs := hP (mem_image_of_mem P.param hp)
    have slab' : lateralShift a (P.param p) ∈ slab := G.surface.in_slab (P.param p) hs
    exact (AmbientIsotopy.tangentEndpoint_eq_of_eventuallyEq slab' (agree _ hs) _).trans
      (I.tangentEndpoint_inShear ha (P.param p,w))
  rw [show U.orientedSupport = (P.shear ha).orientedSupport from SmoothPatch.orientedSupport_eq_of_eqOn hU,
    show V.orientedSupport = (Q.shear ha).orientedSupport from SmoothPatch.orientedSupport_eq_of_eqOn hV,
    P.shear_orientedSupport, Q.shear_orientedSupport, he, h]

include agree in
private theorem transport_base (P Q U V : SmoothPatch) (d e : Base)
    (hU : EqOn U.param (lateralShift a ∘ P.param) unitSquare)
    (hV : EqOn V.param (lateralShift a ∘ Q.param) unitSquare)
    (hP : P.support ⊆ G.surface.support) (h : I.endpoint '' P.base d = Q.base e) :
    M.endpoint '' U.base d = V.base e := by
  rw [show U.base d = (P.shear ha).base d from SmoothPatch.base_eq_of_eqOn hU d,
    show V.base e = (Q.shear ha).base e from SmoothPatch.base_eq_of_eqOn hV e,
    P.shear_base, Q.shear_base, transport_image ha agree ((P.base_subset_support d).trans hP), h]

include A B m agree

theorem LateralInclusion.transport_band (i : Fin G.surface.bands) :
    M.tangentEndpoint '' (L.surface.band (iB i)).orientedSupport =
      (N.surface.band (jB (m.bands i))).orientedSupport ∧
    (∃ e : Base ≃ Base, e (L.surface.band (iB i)).start = (N.surface.band (jB (m.bands i))).start ∧
      ∀ d, M.endpoint '' (L.surface.band (iB i)).base d = (N.surface.band (jB (m.bands i))).base (e d)) ∧
    L.bandColor (iB i) = N.bandColor (jB (m.bands i)) := by
  obtain ⟨e,he,hm⟩ := m.band_bases i
  refine ⟨transport_oriented ha agree _ _ _ _ (A.band i) (B.band _) (G.surface.band_subset i) (m.band_surface i),
    ⟨e,by rw [A.start,B.start,he],fun d ↦ transport_base ha agree _ _ _ _ _ _ (A.band i)
      (B.band _) (G.surface.band_subset i) (hm d)⟩,?_⟩
  exact (A.band_color i).trans ((m.band_color i).trans (B.band_color _).symm)

theorem LateralInclusion.transport_annulus (i : Fin G.surface.annuli) :
    M.tangentEndpoint '' (L.surface.annulus (iA i)).orientedSupport =
      (N.surface.annulus (jA (m.annuli i))).orientedSupport ∧
    M.endpoint '' (L.surface.annulus (iA i)).directedBoundary = (N.surface.annulus (jA (m.annuli i))).directedBoundary ∧
    L.annulusColor (iA i) = N.annulusColor (jA (m.annuli i)) := by
  refine ⟨transport_oriented ha agree _ _ _ _ (A.annulus i) (B.annulus _) (G.surface.annulus_subset i)
    (m.annulus_surface i),?_,(A.annulus_color i).trans ((m.annulus_color i).trans (B.annulus_color _).symm)⟩
  rw [Annulus.directedBoundary,Annulus.directedBoundary,A.direction,B.direction]
  exact transport_base ha agree _ _ _ _ _ _ (A.annulus i) (B.annulus _) (G.surface.annulus_subset i)
    (m.annulus_direction i)

theorem LateralInclusion.transport_coupon (i : Fin G.surface.coupons) :
    M.tangentEndpoint '' (L.surface.coupon (iC i)).orientedSupport =
      (N.surface.coupon (jC (m.coupons i))).orientedSupport ∧
    (∀ e, M.endpoint '' (L.surface.coupon (iC i)).base e = (N.surface.coupon (jC (m.coupons i))).base e) ∧
    (∀ e, (L.surface.attachmentImages (iC i) e).map (M.endpoint '' ·) =
      N.surface.attachmentImages (jC (m.coupons i)) e) ∧
    (∀ e, L.surface.couponBoundary L.bandColor (iC i) e =
      N.surface.couponBoundary N.bandColor (jC (m.coupons i)) e) ∧ HEq (L.couponColor (iC i)) (N.couponColor (jC (m.coupons i))) := by
  refine ⟨transport_oriented ha agree _ _ _ _ (A.coupon i) (B.coupon _) (G.surface.coupon_subset i)
    (m.coupon_surface i), fun e ↦ transport_base ha agree _ _ _ _ e e (A.coupon i) (B.coupon _)
      (G.surface.coupon_subset i) (m.coupon_bases i e),?_,
    fun e ↦ (A.boundary i e).symm.trans ((m.coupon_boundary i e).trans (B.boundary _ e)),
    (A.color i).symm.trans ((m.coupon_color i).trans (B.color _))⟩
  intro e
  rw [← A.attachments,← B.attachments,← m.coupon_attachments,List.map_map,List.map_map]
  apply List.map_congr_left
  intro S hS
  apply transport_image ha agree
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hS
  rintro p ⟨x,hx,rfl⟩
  exact G.surface.coupon_subset i ((G.surface.coupon i).base_subset_support e ⟨x,
    ⟨(G.surface.interval i e j).left_pos.le.trans hx.1,hx.2.trans (G.surface.interval i e j).right_lt_one.le⟩,rfl⟩)

end Turaev94.RibbonGraphs

