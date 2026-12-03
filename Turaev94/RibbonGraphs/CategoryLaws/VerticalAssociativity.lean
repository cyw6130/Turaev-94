/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
import Turaev94.RibbonGraphs.CategoryLaws.RebracketedLayers
import Turaev94.RibbonGraphs.CategoryLaws.StackedRibbonFamilies

/-!
# Decorated vertical associativity

The rebracketing isotopy carries each color family, all directed edges and
every ordered coupon attachment to the other stack. The connected-component
matching recovers bands and closed annuli with their respective decorations.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u : List (SignedColor C)} {G : ColoredRibbonSurface C r s}
  {H : ColoredRibbonSurface C s t} {K : ColoredRibbonSurface C t u}
  {A : ColoredRibbonSurface C r t} {B : ColoredRibbonSurface C s u} {X Y : ColoredRibbonSurface C r u}

private theorem in_half {r₀ s₀ r₁ s₁ : List (SignedColor C)}
    {L : ColoredRibbonSurface C r₀ s₀} {N : ColoredRibbonSurface C r₁ s₁} {i j a}
    (h : CompressedCoupon L N a i j) : CouponTransport L N i j (AffineLayer.half a).point (AffineLayer.half a).tangent := by
  rw [AffineLayer.half_point,AffineLayer.half_tangent]
  exact h.transport

private theorem in_layers {r₀ s₀ r₁ s₁ r₂ s₂ : List (SignedColor C)}
    {L : ColoredRibbonSurface C r₀ s₀} {N : ColoredRibbonSurface C r₁ s₁} {M : ColoredRibbonSurface C r₂ s₂}
    {i j k a b} (h : CompressedCoupon L N a i j) (g : CompressedCoupon N M b j k) :
    CouponTransport L M i k ((AffineLayer.half a).trans (AffineLayer.half b)).point
      ((AffineLayer.half a).trans (AffineLayer.half b)).tangent := by
  rw [AffineLayer.trans_point,AffineLayer.trans_tangent]
  exact (in_half h).trans (in_half g)

/-- Associativity of stacking for arbitrary decorated representatives and both intermediate stacks. -/
theorem ambientIsotopic_stack_assoc (a : StackedRepresentative G H A) (b : StackedRepresentative H K B)
    (x : StackedRepresentative A K X) (y : StackedRepresentative G B Y) : AmbientIsotopic X Y := by
  obtain ⟨I,⟨g⟩,⟨h⟩,⟨k⟩⟩ := exists_rebracketed_layers G H K
  let q := x.coupons.symm.trans ((a.coupons.symm.sumCongr (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr b.coupons).trans y.coupons)))
  have coupons (i) : CouponTransport X Y i (q i) I.endpoint I.tangentEndpoint := by
    obtain ⟨i|i,rfl⟩ := x.coupons.surjective i
    · obtain ⟨i|i,rfl⟩ := a.coupons.surjective i <;>
        dsimp only [q,Equiv.trans_apply] <;> rw [Equiv.symm_apply_apply] <;>
        simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
      · exact g.compare_coupon (in_layers (a.lower_coupon i) (x.lower_coupon _)) (in_half (y.lower_coupon i))
      · exact h.compare_coupon (in_layers (a.upper_coupon i) (x.lower_coupon _))
          (in_layers (b.lower_coupon i) (y.upper_coupon _))
    · dsimp only [q,Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      exact k.compare_coupon (in_half (x.upper_coupon i)) (in_layers (b.upper_coupon i) (y.upper_coupon _))
  apply ambientIsotopic_of_ribbon_families (F := I) _ _ (q := q)
    ⟨fun i ↦ (coupons i).orientation,fun i ↦ (coupons i).bases,fun i ↦ (coupons i).attachments,
      fun i ↦ (coupons i).boundary,fun i ↦ (coupons i).color⟩
  · intro V
    have g' := g.image_oriented V
    have h' := h.image_oriented V
    have k' := k.image_oriented V
    simp only [AffineLayer.trans_tangent,AffineLayer.half_tangent,image_comp] at g' h' k'
    rw [x.orientedRibbons_eq,a.orientedRibbons_eq,y.orientedRibbons_eq,b.orientedRibbons_eq]
    simp only [image_union,g',h',k',union_assoc]
  · have g' := g.image_sides
    have h' := h.image_sides
    have k' := k.image_sides
    simp only [AffineLayer.trans_point,AffineLayer.half_point,image_comp] at g' h' k'
    rw [x.ribbonSides_eq,a.ribbonSides_eq,y.ribbonSides_eq,b.ribbonSides_eq]
    simp only [image_union,g',h',k',union_assoc]

end Turaev94.RibbonGraphs

