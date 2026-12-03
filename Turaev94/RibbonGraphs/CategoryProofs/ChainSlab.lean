/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainField
public import Turaev94.RibbonGraphs.CategoryProofs.ChainComponents
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Orientation and outer collars of the glued subset

Compression transports transverse vectors in each half. The adapted fields
agree at every shared point, so pasting on the two compact supports gives a
continuous transverse field, including on the new annuli.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory
open scoped ContDiff

theorem stackedSupport_in_slab (G : RibbonSurface k l) (H : RibbonSurface l m)
    {p : Space} (hp : p ∈ stackedSupport G H) : p.2.2 ∈ Icc 0 1 := by
  obtain ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ := hp
  · change 0 ≤ 0+x.2.2/2 ∧ 0+x.2.2/2 ≤ 1
    constructor <;> linarith [(G.in_slab _ hx).1,(G.in_slab _ hx).2]
  · change 0 ≤ 1/2+x.2.2/2 ∧ 1/2+x.2.2/2 ≤ 1
    constructor <;> linarith [(H.in_slab _ hx).1,(H.in_slab _ hx).2]

theorem stackedSupport_outer_collars (G : RibbonSurface k l) (H : RibbonSurface l m) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      (∀ p : Space, p.2.2 ∈ Icc 0 δ → (p ∈ stackedSupport G H ↔ ∃ i : Fin k, p ∈ standardInterval i p.2.2)) ∧
      ∀ p : Space, p.2.2 ∈ Icc (1-δ) 1 → (p ∈ stackedSupport G H ↔ ∃ i : Fin m, p ∈ standardInterval i p.2.2) := by
  obtain ⟨a,ha,ha',lo,_⟩ := G.collars
  obtain ⟨b,hb,hb',_,hi⟩ := H.collars
  let d := min a b
  have hd : 0 < d := lt_min ha hb
  have da : d ≤ a := min_le_left ..
  have db : d ≤ b := min_le_right ..
  refine ⟨d/2,by linarith,by linarith,?_,?_⟩
  · rintro ⟨x,y,z⟩ hz
    rw [mem_stackedSupport_iff]
    have hh : (x,y,2*z-1) ∉ H.support := fun h ↦ by linarith [(H.in_slab _ h).1,hz.2]
    rw [or_iff_left hh,lo _ ⟨by linarith [hz.1],by linarith [hz.2]⟩]
    exact exists_congr fun i ↦ mem_standardInterval_change_height i x y _ _
  · rintro ⟨x,y,z⟩ hz
    rw [mem_stackedSupport_iff]
    have hg : (x,y,2*z) ∉ G.support := fun h ↦ by linarith [(G.in_slab _ h).2,hz.1]
    rw [or_iff_right hg,hi _ ⟨by linarith [hz.1],by linarith [hz.2]⟩]
    exact exists_congr fun i ↦ mem_standardInterval_change_height i x y _ _

private theorem expand_compress (a : ℝ) (x : Space) : expandHeight a (compressHeight a x) = x := by
  obtain ⟨x,y,z⟩ := x
  simp only [compressHeight,expandHeight_apply,Prod.mk.injEq,true_and]
  ring

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

/-- Orientation of all the individual images with a single continuous field. -/
structure StackOrientation (v : Space → Space) : Prop where
  continuous : ContinuousOn v (stackedSupport G.surface H.surface)
  joined : ∀ A x, x ∈ JoinedBand.support G.surface H.surface A → (x,v x) ∈ joinedOrientation G H A
  lowerAnnulus : ∀ a, ((G.surface.annulus a).compress 0).positivelyOriented v
  upperAnnulus : ∀ a, ((H.surface.annulus a).compress (1/2)).positivelyOriented v
  lowerCoupon : ∀ q, ((G.surface.coupon q).compress 0).positivelyOriented v
  upperCoupon : ∀ q, ((H.surface.coupon q).compress (1/2)).positivelyOriented v
  boundary : ∀ x ∈ stackedSupport G.surface H.surface, x.2.2 = 0 ∨ x.2.2 = 1 →
    0 < orientedVolume (1,0,0) (0,0,1) (v x)

theorem exists_stackOrientation : ∃ v, StackOrientation G H v := by
  classical
  obtain ⟨g,hg,eg⟩ := G.surface.exists_field_at_plane .top
  obtain ⟨h,hh,eh⟩ := H.surface.exists_field_at_plane .bottom
  let A := compressHeight 0 '' G.surface.support
  let B := compressHeight (1/2) '' H.surface.support
  let f (a : ℝ) (u : Space → Space) (x : Space) := compressLinear (u (expandHeight a x))
  let v (x : Space) := if x ∈ A then f 0 g x else f (1/2) h x
  have left (x) (hx : x ∈ A) : v x = f 0 g x := ite_eq_left hx
  have right (x) (hx : x ∈ B) : v x = f (1/2) h x := by
    by_cases hl : x ∈ A
    · obtain ⟨p,hp,rfl⟩ := hl
      obtain ⟨q,hq,he⟩ := hx
      rw [left _ (mem_image_of_mem _ hp)]
      have hz := congrArg (fun w : Space ↦ w.2.2) he
      change 1/2+q.2.2/2 = 0+p.2.2/2 at hz
      have pz : p.2.2 = 1 := by linarith [(G.surface.in_slab _ hp).2,(H.surface.in_slab _ hq).1]
      have qz : q.2.2 = 0 := by linarith
      dsimp only [f]; rw [expand_compress,eg p pz,← he,expand_compress,eh q qz]
    · exact ite_eq_right hl
  have cf {k' l' : ℕ} (K : RibbonSurface k' l') (a : ℝ) (u : Space → Space) (hu : ContinuousOn u K.support) :
      ContinuousOn (f a u) (compressHeight a '' K.support) := by
    have hc : Continuous (expandHeight a) := continuous_const.add expandLinear.continuous
    exact compressLinear.continuous.comp_continuousOn (hu.comp hc.continuousOn (by
      rintro _ ⟨p,hp,rfl⟩; simpa only [expand_compress] using hp))
  have transport {k' l' : ℕ} (P : SmoothPatch) (K : RibbonSurface k' l') (a : ℝ) (u : Space → Space)
      (hu : P.positivelyOriented u) (hP : P.support ⊆ K.support)
      (hv : ∀ x ∈ compressHeight a '' K.support, v x = f a u x) : (P.compress a).positivelyOriented v := by
    intro p hp
    change (P.compress a).PositiveAt p (v (compressHeight a (P.param p)))
    rw [hv _ (mem_image_of_mem _ (hP (mem_image_of_mem _ hp)))]
    simp only [f,expand_compress]
    exact (P.compress_positiveAt_iff ..).mpr (hu p hp)
  refine ⟨v,⟨((cf _ _ _ hg.continuous).congr left).union_of_isClosed ((cf _ _ _ hh.continuous).congr right)
    (G.surface.isCompact.image (contDiff_compressHeight _).continuous).isClosed
    (H.surface.isCompact.image (contDiff_compressHeight _).continuous).isClosed,?_,
    fun a ↦ transport _ _ _ _ (hg.annuli a) (G.surface.annulus_subset a) left,
    fun a ↦ transport _ _ _ _ (hh.annuli a) (H.surface.annulus_subset a) right,
    fun q ↦ transport _ _ _ _ (hg.coupons q) (G.surface.coupon_subset q) left,
    fun q ↦ transport _ _ _ _ (hh.coupons q) (H.surface.coupon_subset q) right,?_⟩⟩
  · intro J x hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨b,?_⟩
    obtain ⟨b,hJ⟩ := b
    cases b with
    | inl i =>
      obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hb
      refine ⟨(_,g _),⟨p,hp,rfl,hg.bands i p hp⟩,Prod.ext rfl ?_⟩
      rw [left _ (mem_image_of_mem _ (G.surface.band_subset _ (mem_image_of_mem _ hp)))]
      simp only [f,expand_compress,compressLinear_apply]; rfl
    | inr i =>
      obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hb
      refine ⟨(_,h _),⟨p,hp,rfl,hh.bands i p hp⟩,Prod.ext rfl ?_⟩
      rw [right _ (mem_image_of_mem _ (H.surface.band_subset _ (mem_image_of_mem _ hp)))]
      simp only [f,expand_compress,compressLinear_apply]; rfl
  · rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) hz
    · have he : x.2.2 = 0 := by
        change 0+x.2.2/2 = 0 ∨ 0+x.2.2/2 = 1 at hz
        cases hz <;> linarith [(G.surface.in_slab _ hx).2]
      rw [left _ (mem_image_of_mem _ hx)]
      simpa [f,expand_compress,compressLinear_apply,orientedVolume] using hg.boundary _ hx (.inl he)
    · have he : x.2.2 = 1 := by
        change 1/2+x.2.2/2 = 0 ∨ 1/2+x.2.2/2 = 1 at hz
        cases hz <;> linarith [(H.surface.in_slab _ hx).1]
      rw [right _ (mem_image_of_mem _ hx)]
      simpa [f,expand_compress,compressLinear_apply,orientedVolume] using hh.boundary _ hx (.inr he)

end Turaev94.RibbonGraphs
