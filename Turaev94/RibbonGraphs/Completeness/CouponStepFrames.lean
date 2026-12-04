/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponStepSamples
public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsRepresentative
import Turaev94.RibbonGraphs.StandardPosition.CouponContacts
public import Turaev94.RibbonGraphs.CategoryLaws.LocalizedIsotopy
import Turaev94.RibbonGraphs.Completeness.CouponLocalization
import Turaev94.RibbonGraphs.CategoryLaws.MatchingSupport
import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardStability

/-!
# Fixing matched material coupon frames at a sample

Localize the coupon part of a matched motion in any neighborhood of its
tracks. Pull the target back by that factor. The residual endpoint has the
identity germ on every marked coupon, so the original five frame coordinates,
marked bases, attachment intervals and positive chart orientation all survive.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t} {I : AmbientIsotopy}

/-- A matching which is the identity near a coupon preserves its full frame
and blackboard orientation even when the target parametrizes it differently. -/
theorem ColoredMatching.coupon_frame_of_fixed_germ (m : ColoredMatching I G H)
    (q : Fin G.surface.coupons) {F : CouponFrame} (flat : F.Realizes (G.surface.coupon q))
    (black : (G.surface.coupon q).IsBlackboard)
    (fixed : ∀ p ∈ (G.surface.coupon q).support, I.endpoint =ᶠ[𝓝 p] id) :
    F.Realizes (H.surface.coupon (m.coupons q)) ∧
      (H.surface.coupon (m.coupons q)).IsBlackboard := by
  let P := G.surface.coupon q
  let Q := H.surface.coupon (m.coupons q)
  have same {A : Set Space} (sub : A ⊆ P.support) : I.endpoint '' A = A :=
    (show EqOn I.endpoint id A from fun x hx ↦ (fixed x (sub hx)).eq_of_nhds).image_eq.trans (image_id A)
  obtain ⟨_,_,_,_,og,_⟩ := G.surface.orientation
  obtain ⟨_,_,_,_,oh,_⟩ := H.surface.orientation
  have supp : P.support = Q.support := (same Subset.rfl).symm.trans
    (I.image_support_of_oriented (og q) (oh _) (m.coupon_surface q))
  refine ⟨⟨supp.symm.trans flat.1,fun e ↦ (m.coupon_bases q e).symm.trans
    ((same (P.base_subset_support e)).trans (flat.2 e))⟩,?_⟩
  apply Q.isBlackboard_iff_positivelyOriented.mpr
  intro x hx
  have mem : Q.param x ∈ P.support := supp ▸ mem_image_of_mem _ hx
  obtain ⟨y,hy,he⟩ := mem
  let v : Space := (0,-1,0)
  have germ := fixed (P.param y) (mem_image_of_mem P.param hy)
  have tan : I.tangentEndpoint (P.param y,v) = (Q.param x,v) := by
    change (I.endpoint (P.param y), fderiv ℝ I.endpoint (P.param y) v) = _
    rw [germ.eq_of_nhds,germ.fderiv_eq,fderiv_id]
    exact congrArg (·,v) he
  have hit : (Q.param x,v) ∈ Q.orientedSupport := by
    rw [← m.coupon_surface q]
    exact ⟨_,⟨y,hy,rfl,P.isBlackboard_iff_positivelyOriented.mp black y hy⟩,tan⟩
  obtain ⟨z,hz,hzx,vol⟩ := hit
  exact Q.embedding hz hx hzx ▸ vol

/-- Factor a matched endpoint into a motion fixing all coupon germs at the
endpoint followed by a motion supported in the prescribed coupon-track
neighborhood. The middle surface has exactly the starting frames. -/
theorem ColoredMatching.exists_fixed_coupon_factor (m : ColoredMatching I G H)
    (D : StandardProjection G) {U : Set Space} (op : IsOpen U)
    (contains : I.track (⋃ q, (G.surface.coupon q).support) ⊆ U) :
    ∃ (L : AmbientIsotopy) (hc : L.symm.FixesCollars)
      (residual : ColoredMatching (I.trans L.symm) G (H.moved L.symm hc)),
      residual.coupons = m.coupons ∧
      (∀ t p, p ∉ U → L.forward (t,p) = p) ∧
      (∀ q p, p ∈ (G.surface.coupon q).support → (I.trans L.symm).endpoint =ᶠ[𝓝 p] id) ∧
      (∀ q, (D.frame q).Realizes ((H.moved L.symm hc).surface.coupon (m.coupons q)) ∧
        ((H.moved L.symm hc).surface.coupon (m.coupons q)).IsBlackboard) ∧
      AmbientIsotopic (H.moved L.symm hc) H := by
  let K := ⋃ q, (G.surface.coupon q).support
  have cp : IsCompact K := isCompact_iUnion fun q ↦ (G.surface.coupon q).isCompact_support
  let V := {p : Space | p.2.2 ∈ Ioo (0:ℝ) 1}
  have vo : IsOpen V := isOpen_Ioo.preimage continuous_snd.snd
  have sub : I.track K ⊆ U ∩ V := by
    intro p hp
    refine ⟨contains hp,?_⟩
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := hp
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    exact I.height_mem_Ioo ht (G.surface.coupon_interior q hq)
  obtain ⟨T,hT,small,large⟩ := exists_compact_between (I.isCompact_track cp) (op.inter vo) sub
  obtain ⟨L,germ,_,out⟩ := I.exists_localized_motion cp isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr small)
  have hc := AmbientIsotopy.fixesCollars_of_eqOn_compl (J := L.symm) hT (fun _ h ↦ (large h).2)
    (fun p hp outside ↦ by
      have eq := out 1 p (fun h ↦ outside (interior_subset h))
      simpa only [show L.endpoint p = p from eq] using L.leftInvOn_endpoint hp)
  let residual := m.trans (H.matching_moved L.symm hc)
  have fix (q) (p) (hp : p ∈ (G.surface.coupon q).support) : (I.trans L.symm).endpoint =ᶠ[𝓝 p] id := by
    have nb : slab ∈ 𝓝 p := mem_of_superset (vo.mem_nhds (G.surface.coupon_interior q hp))
      (fun _ hx ↦ Ioo_subset_Icc_self hx)
    have near := germ p (mem_iUnion.mpr ⟨q,hp⟩)
    rw [nhdsWithin_eq_nhds.mpr nb] at near
    filter_upwards [near,nb] with x hx hs
    change L.symm.endpoint (I.endpoint x) = x
    rw [← hx]
    exact L.leftInvOn_endpoint hs
  exact ⟨L,hc,residual,rfl,fun t p hp ↦ out t p (fun h ↦ hp (large (interior_subset h)).1),
    fix,fun q ↦ residual.coupon_frame_of_fixed_germ q (D.flat q) (D.coupon_blackboard q) (fix q),
    ⟨L.symm.symm,⟨(H.matching_moved L.symm hc).symm⟩⟩⟩

end Turaev94.RibbonGraphs
