/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainDisjoint

/-!
# Coupon contacts of joined bands

A coupon intersection originates in the same half-slab as the coupon.
Its original attachment port survives and belongs to the corresponding open
component. A closed component is consequently disjoint from every coupon.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StackAssembly

open Set CategoryTheory MonoidalCategory LateralPlacement StackPorts
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

private theorem oldEnd_lower {q e i b a} (h : G.surface.ends (b,a) = .coupon q e i) :
    oldEnd G.surface H.surface (lowerCoupon G.surface H.surface q e i) = (.inl b,a) := by
  unfold oldEnd
  rw [original_lowerCoupon,(originalEnds ..).symm_apply_eq]
  exact congrArg Sum.inl h.symm

private theorem oldEnd_upper {q e i b a} (h : H.surface.ends (b,a) = .coupon q e i) :
    oldEnd G.surface H.surface (upperCoupon G.surface H.surface q e i) = (.inr b,a) := by
  unfold oldEnd
  rw [original_upperCoupon,(originalEnds ..).symm_apply_eq]
  exact congrArg Sum.inr h.symm

private theorem coupon_contact_source (A : JoinedBand G.surface H.surface)
    (q : Fin (pieces G H).coupons) (x : Space) (hx : x ∈ A.support G.surface H.surface)
    (hq : x ∈ ((pieces G H).coupon q).support) :
    ∃ e i, let p : Target G.surface H.surface := .coupon q e i
      joinedComponent G.surface H.surface (oldEnd G.surface H.surface p).1 = A ∧
      x ∈ oldBase G H (oldEnd G.surface H.surface p) := by
  obtain ⟨⟨b,hb⟩,hx⟩ := mem_iUnion.mp hx
  change x ∈ compressedBand G.surface H.surface b at hx
  induction q using Fin.addCases with
  | left q =>
    rw [lower_coupon_apply] at hq
    change x ∈ ((G.surface.coupon q).toSmoothPatch.compress 0).support at hq
    rw [SmoothPatch.compress_support] at hq
    cases b with
    | inl b =>
      have hboth : x ∈ compressHeight 0 '' ((G.surface.band b).support ∩ (G.surface.coupon q).support) :=
        by rw [image_inter (compressHeight_injective 0)]; exact ⟨hx,hq⟩
      obtain ⟨y,hy,rfl⟩ := hboth
      obtain ⟨a,d,i,he,hy⟩ := (G.surface.band_coupon b q y).mp hy
      refine ⟨d,Fin.cast (by simp [combinedArity]) i,?_⟩
      change joinedComponent _ _ (oldEnd _ _ (lowerCoupon _ _ q d i)).1 = A ∧ _ ∈ oldBase _ _ (oldEnd _ _ (lowerCoupon _ _ q d i))
      rw [oldEnd_lower G H he]
      exact ⟨hb,mem_image_of_mem _ hy⟩
    | inr b =>
      have hd := disjoint_halves (fun _ h ↦ (G.surface.coupon_interior q h).2.le)
        (fun _ h ↦ (H.surface.in_slab _ (H.surface.band_subset b h)).1) (.inl fun _ h ↦ (G.surface.coupon_interior q h).2)
      exact (disjoint_left.mp hd hq hx).elim
  | right q =>
    rw [upper_coupon_apply] at hq
    change x ∈ ((H.surface.coupon q).toSmoothPatch.compress (1/2)).support at hq
    rw [SmoothPatch.compress_support] at hq
    cases b with
    | inl b =>
      have hd := disjoint_halves (fun _ h ↦ (G.surface.in_slab _ (G.surface.band_subset b h)).2)
        (fun _ h ↦ (H.surface.coupon_interior q h).1.le) (.inr fun _ h ↦ (H.surface.coupon_interior q h).1)
      exact (disjoint_left.mp hd hx hq).elim
    | inr b =>
      have hboth : x ∈ compressHeight (1/2) '' ((H.surface.band b).support ∩ (H.surface.coupon q).support) :=
        by rw [image_inter (compressHeight_injective (1/2))]; exact ⟨hx,hq⟩
      obtain ⟨y,hy,rfl⟩ := hboth
      obtain ⟨a,d,i,he,hy⟩ := (H.surface.band_coupon b q y).mp hy
      refine ⟨d,Fin.cast (by simp [combinedArity]) i,?_⟩
      change joinedComponent _ _ (oldEnd _ _ (upperCoupon _ _ q d i)).1 = A ∧ _ ∈ oldBase _ _ (oldEnd _ _ (upperCoupon _ _ q d i))
      rw [oldEnd_upper G H he]
      exact ⟨hb,mem_image_of_mem _ hy⟩

theorem coupon_annulus (q : Fin (pieces G H).coupons) (a : Fin (pieces G H).annuli) :
    Disjoint ((pieces G H).coupon q).support ((pieces G H).annulus a).support := by
  obtain ⟨a,rfl⟩ := (annulusEquiv G H).surjective a
  rw [annulus_apply]
  obtain a|A := a
  · exact coupon_oldAnnulus G H q a
  · rw [(annulusOf_spec ..).support]
    apply disjoint_left.mpr
    intro x hq hx
    obtain ⟨d,i,hc,_⟩ := coupon_contact_source G H A.val q x hx hq
    rw [source_component] at hc
    exact ((componentEnds G H).symm (.coupon q d i)).1.property (hc ▸ A.property)

theorem band_coupon (b : Fin (pieces G H).bands) (q : Fin (pieces G H).coupons) (x : Space) :
    x ∈ ((pieces G H).band b).support ∩ ((pieces G H).coupon q).support ↔
      ∃ e d i, ends G H (b,e) = .coupon q d i ∧ x ∈ ((pieces G H).band b).base e := by
  constructor
  · rintro ⟨hx,hq⟩
    obtain ⟨A,rfl⟩ := (bandEquiv G H).surjective b
    rw [band_apply,(bandOf_spec ..).support] at hx
    obtain ⟨d,i,hc,hx⟩ := coupon_contact_source G H A.val q x hx hq
    let p : Target G.surface H.surface := .coupon q d i
    have hA : ((componentEnds G H).symm p).1 = A := Subtype.ext ((source_component G H p).symm.trans hc)
    let e := ((componentEnds G H).symm p).2
    have he : (ends G H).symm p = (bandEquiv G H A,e) := by rw [ends_symm_apply,hA]
    have base := base_at_port G H p
    rw [he] at base
    exact ⟨e,d,i,((ends G H).symm_apply_eq.mp he).symm,base.symm ▸ hx⟩
  · rintro ⟨e,d,i,he,hx⟩
    refine ⟨((pieces G H).band b).base_subset_support e hx,?_⟩
    rw [band_base,he] at hx
    obtain ⟨w,hw,rfl⟩ := hx
    let I := combinedInterval G.surface H.surface q d i
    exact mem_image_of_mem _ (show (w,d.coordinate) ∈ unitSquare from
      ⟨⟨I.left_pos.le.trans hw.1,hw.2.trans I.right_lt_one.le⟩,by cases d <;> norm_num [Base.coordinate]⟩)

end Turaev94.RibbonGraphs.StackAssembly
