/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.RibbonComponents
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Detecting bands among the connected ribbon pieces

Every band meets an exterior plane or a coupon along its base. Each annulus
avoids both planes and all coupons. This characterizes the two kinds of
ribbon pieces from their supports under a matching of the coupons.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set

/-- The union of the two boundary planes and all coupon supports. -/
def RibbonPieces.portRegion (P : RibbonPieces) : Set Space :=
  {x | x.2.2 = 0 ∨ x.2.2 = 1 ∨ ∃ q, x ∈ (P.coupon q).support}

theorem RibbonSurface.ribbon_isLeft_iff_meets_ports (G : RibbonSurface k l) (i : RibbonIndex G.toRibbonPieces) :
    i.isLeft ↔ ((G.ribbonPatch i).support ∩ G.portRegion).Nonempty := by
  cases i with
  | inl b =>
    refine ⟨fun _ ↦ ?_,fun _ ↦ rfl⟩
    let p := (G.band b).param (0,Base.bottom.coordinate)
    have hp : p ∈ (G.band b).base .bottom := ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
    refine ⟨p,(G.band b).base_subset_support _ hp,?_⟩
    cases he : G.ends (b,.bottom) with
    | input i => rw [G.base_eq,he] at hp; exact Or.inl hp.2.2
    | output i => rw [G.base_eq,he] at hp; exact Or.inr (Or.inl hp.2.2)
    | coupon q e i => exact Or.inr (Or.inr ⟨q,((G.band_coupon b q p).mpr ⟨_,_,_,he,hp⟩).2⟩)
  | inr a =>
    refine ⟨(fun h ↦ by cases h),?_⟩
    rintro ⟨p,hp,h|h|⟨q,h⟩⟩
    · exact ((G.annulus_interior a hp).1.ne' h).elim
    · exact ((G.annulus_interior a hp).2.ne h).elim
    · exact (disjoint_left.mp (G.coupon_annulus q a) h hp).elim

theorem AmbientIsotopy.mem_portRegion_iff (F : AmbientIsotopy) (G H : RibbonSurface k l)
    (q : Fin G.coupons ≃ Fin H.coupons)
    (coupons : ∀ i, F.endpoint '' (G.coupon i).support = (H.coupon (q i)).support)
    {x : Space} (hx : x ∈ slab) : F.endpoint x ∈ H.portRegion ↔ x ∈ G.portRegion := by
  let y := F.endpoint x
  have recover (h : y.2.2 = 0 ∨ y.2.2 = 1) : y = x :=
    (F.symm.fixed 1 ⟨zero_le_one,le_rfl⟩ y h).symm.trans (F.leftInvOn_endpoint hx)
  constructor
  · rintro (h|h|⟨j,h⟩)
    · exact Or.inl (by rwa [← recover (.inl h)])
    · exact Or.inr (Or.inl (by rwa [← recover (.inr h)]))
    · obtain ⟨i,rfl⟩ := q.surjective j
      rw [← coupons] at h
      obtain ⟨z,hz,he⟩ := h
      have eq := F.leftInvOn_endpoint.injOn (G.in_slab _ (G.coupon_subset _ hz)) hx he
      exact Or.inr (Or.inr ⟨i,eq ▸ hz⟩)
  · rintro (h|h|⟨i,h⟩)
    · exact Or.inl (by change (F.forward (1,x)).2.2 = 0; rw [F.fixed 1 ⟨zero_le_one,le_rfl⟩ x (.inl h),h])
    · exact Or.inr (Or.inl (by change (F.forward (1,x)).2.2 = 1; rw [F.fixed 1 ⟨zero_le_one,le_rfl⟩ x (.inr h),h]))
    · exact Or.inr (Or.inr ⟨q i,coupons i ▸ mem_image_of_mem F.endpoint h⟩)

/-- A support bijection that respects the coupon patches preserves the band/annulus distinction. -/
theorem AmbientIsotopy.ribbon_isLeft_iff (F : AmbientIsotopy) (G H : RibbonSurface k l)
    (q : Fin G.coupons ≃ Fin H.coupons)
    (coupons : ∀ i, F.endpoint '' (G.coupon i).support = (H.coupon (q i)).support)
    (i : RibbonIndex G.toRibbonPieces) (j : RibbonIndex H.toRibbonPieces)
    (h : F.endpoint '' (G.ribbonPatch i).support = (H.ribbonPatch j).support) :
    i.isLeft ↔ j.isLeft := by
  rw [G.ribbon_isLeft_iff_meets_ports,H.ribbon_isLeft_iff_meets_ports,← h]
  have slab_in {x : Space} (hx : x ∈ (G.ribbonPatch i).support) : x ∈ slab := by
    cases i with
    | inl b => exact G.in_slab _ (G.band_subset _ hx)
    | inr a => exact G.in_slab _ (G.annulus_subset _ hx)
  constructor
  · rintro ⟨x,hx,hp⟩
    exact ⟨_,mem_image_of_mem F.endpoint hx,(F.mem_portRegion_iff G H q coupons (slab_in hx)).mpr hp⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,hx,(F.mem_portRegion_iff G H q coupons (slab_in hx)).mp hp⟩

end Turaev94.RibbonGraphs

