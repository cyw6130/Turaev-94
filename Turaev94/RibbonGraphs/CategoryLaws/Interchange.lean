/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.JuxtaposedSurface
import Turaev94.RibbonGraphs.CategoryLaws.InterchangePlacement
import Turaev94.RibbonGraphs.CategoryLaws.InterchangeSquare
import Turaev94.RibbonGraphs.CategoryLaws.CouponTransport
import Turaev94.RibbonGraphs.CategoryLaws.StackedRibbonFamilies
import Turaev94.RibbonGraphs.CategoryLaws.JuxtaposedRibbonFamilies
import Turaev94.RibbonGraphs.CategoryLaws.ShearMatching
import Turaev94.RibbonGraphs.CategoryProofs.LateralMatching

/-!
# Decorated interchange of composition and juxtaposition

In a compatible placement the same shear identifies the two orders on
all four input layers, including their oriented ribbon families and
ordered coupon attachments. The matching of individual ribbon components
then follows from connectedness and the external and coupon ports.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u v w : List (SignedColor C)}
  {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
  {U : ColoredRibbonSurface C u v} {V : ColoredRibbonSurface C v w}
  {A : ColoredRibbonSurface C (r++u) (s++v)} {B : ColoredRibbonSurface C (s++v) (t++w)}
  {L : ColoredRibbonSurface C r t} {N : ColoredRibbonSurface C u w}
  {X Y Z : ColoredRibbonSurface C (r++u) (t++w)}

private theorem oriented_in_slab {r s : List (SignedColor C)} (G : ColoredRibbonSurface C r s) (W : C)
    (p : Space × Space) (hp : p ∈ G.orientedRibbons W) : p.1 ∈ slab := by
  obtain ⟨i,_,h⟩ := hp
  exact G.surface.in_slab _ (G.surface.ribbonPatch_subset _ ((G.surface.ribbonPatch i).fst_mem_of_mem_orientedSupport h))

private theorem sides_in_slab (G : RibbonSurface k l) : G.ribbonSides ⊆ slab := by
  intro p hp
  obtain ⟨i,h⟩ := mem_iUnion.mp hp
  exact G.in_slab _ (G.ribbonPatch_subset i (G.ribbonSide_subset i h))

private theorem match_square (a : Juxtaposition G U A) (b : Juxtaposition H V B)
    (x : StackedRepresentative A B X) (l : StackedRepresentative G H L) (n : StackedRepresentative U V N)
    (y : Juxtaposition L N Y) (F : AmbientIsotopy)
    (al : InterchangeSquare F 0 a.placement.leftShift y.placement.leftShift)
    (ar : InterchangeSquare F 0 a.placement.rightShift y.placement.rightShift)
    (bl : InterchangeSquare F (1/2) b.placement.leftShift y.placement.leftShift)
    (br : InterchangeSquare F (1/2) b.placement.rightShift y.placement.rightShift) : AmbientIsotopic X Y := by
  let q := x.coupons.symm.trans ((a.coupons.symm.sumCongr b.coupons.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans ((l.coupons.sumCongr n.coupons).trans y.coupons)))
  have coupons (i) : CouponTransport X Y i (q i) F.endpoint F.tangentEndpoint := by
    obtain ⟨i|i,rfl⟩ := x.coupons.surjective i
    · obtain ⟨i|i,rfl⟩ := a.coupons.surjective i <;>
        dsimp only [q,Equiv.trans_apply] <;> rw [Equiv.symm_apply_apply] <;>
        simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
      · exact ((a.left.couponTransport a.placement.left_smooth i).trans (x.lower_coupon _).transport).compare
          ((l.lower_coupon i).transport.trans (y.left.couponTransport y.placement.left_smooth _))
          al (al.tangent a.placement.left_smooth y.placement.left_smooth)
      · exact ((a.right.couponTransport a.placement.right_smooth i).trans (x.lower_coupon _).transport).compare
          ((n.lower_coupon i).transport.trans (y.right.couponTransport y.placement.right_smooth _))
          ar (ar.tangent a.placement.right_smooth y.placement.right_smooth)
    · obtain ⟨i|i,rfl⟩ := b.coupons.surjective i <;>
        dsimp only [q,Equiv.trans_apply] <;> rw [Equiv.symm_apply_apply] <;>
        simp only [Equiv.sumCongr_apply,Sum.map_inr,Equiv.symm_apply_apply]
      · exact ((b.left.couponTransport b.placement.left_smooth i).trans (x.upper_coupon _).transport).compare
          ((l.upper_coupon i).transport.trans (y.left.couponTransport y.placement.left_smooth _))
          bl (bl.tangent b.placement.left_smooth y.placement.left_smooth)
      · exact ((b.right.couponTransport b.placement.right_smooth i).trans (x.upper_coupon _).transport).compare
          ((n.upper_coupon i).transport.trans (y.right.couponTransport y.placement.right_smooth _))
          br (br.tangent b.placement.right_smooth y.placement.right_smooth)
  apply ambientIsotopic_of_ribbon_families (F := F) _ _ (q := q)
    ⟨fun i ↦ (coupons i).orientation,fun i ↦ (coupons i).bases,fun i ↦ (coupons i).attachments,
      fun i ↦ (coupons i).boundary,fun i ↦ (coupons i).color⟩
  · intro W
    rw [x.orientedRibbons_eq,a.orientedRibbons_eq,b.orientedRibbons_eq,y.orientedRibbons_eq,
      l.orientedRibbons_eq,n.orientedRibbons_eq]
    simp only [image_union]
    rw [al.image_tangent a.placement.left_smooth y.placement.left_smooth (oriented_in_slab G W),
      ar.image_tangent a.placement.right_smooth y.placement.right_smooth (oriented_in_slab U W),
      bl.image_tangent b.placement.left_smooth y.placement.left_smooth (oriented_in_slab H W),
      br.image_tangent b.placement.right_smooth y.placement.right_smooth (oriented_in_slab V W)]
    ac_rfl
  · rw [x.ribbonSides_eq,a.ribbonSides_eq,b.ribbonSides_eq,y.ribbonSides_eq,l.ribbonSides_eq,n.ribbonSides_eq]
    simp only [image_union]
    rw [al.image (sides_in_slab G.surface),ar.image (sides_in_slab U.surface),
      bl.image (sides_in_slab H.surface),br.image (sides_in_slab V.surface)]
    ac_rfl

/-- Stacking two juxtaposed rows and juxtaposing the two stacked columns agree up to a full
decorated ambient isotopy for every choice of the six presentations. -/
theorem ambientIsotopic_interchange (a : IsJuxtaposition G U A) (b : IsJuxtaposition H V B)
    (x : StackedRepresentative A B X) (l : StackedRepresentative G H L) (n : StackedRepresentative U V N)
    (y : IsJuxtaposition L N Y) : AmbientIsotopic X Y := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨y⟩ := y
  obtain ⟨p,d,hd,d₀,d₁,comm⟩ := exists_interchange_placement a.placement b.placement _ _ l.support n.support
  let F := AmbientIsotopy.ofLateralShift hd d₀ d₁
  have eq : F.endpoint = lateralShift d := AmbientIsotopy.endpoint_ofLateralShift hd d₀ d₁
  apply ambientIsotopic_equivalence.trans (match_square a b x l n (p.juxtaposition (G := L) (H := N)) F ?_ ?_ ?_ ?_)
    (p.juxtaposition.ambientIsotopic y) <;> intro z hz <;> dsimp only [Function.comp_apply] <;> rw [eq]
  · exact (comm z hz).1
  · exact (comm z hz).2.1
  · exact (comm z hz).2.2.1
  · exact (comm z hz).2.2.2

end Turaev94.RibbonGraphs

