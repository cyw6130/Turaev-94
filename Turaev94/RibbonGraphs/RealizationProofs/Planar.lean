/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
public import Turaev94.RibbonGraphs.Coupon

/-!
# Standard projections of planar elementary pieces

In the picture plane the projection detects equality of spatial points. Embedded bands
therefore have no double points, and a core meets a flat coupon exactly at an attached end.
These criteria apply to planar tangles as well as coupons of arbitrary arity.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection

noncomputable section

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

theorem coreCurve_mem_support (p : G.CorePoint) : G.coreCurve p.1 p.2 ∈ G.support := by
  obtain ⟨b | a, z⟩ := p
  · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨b, (1/2, z), ⟨by norm_num, z.property⟩, rfl⟩))
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a, (z, 1/2),
      ⟨⟨z.property.1, z.property.2.le⟩, by norm_num⟩, rfl⟩))

/-- On the disjoint union of all cores the spatial point determines its parameter,
including at the annular seam. -/
theorem coreCurve_injective :
    Function.Injective (fun p : G.CorePoint ↦ G.coreCurve p.1 p.2) := by
  rintro ⟨b | a, z⟩ ⟨c | d, w⟩ h
  · have hz : (1/2, z.val) ∈ unitSquare := ⟨by norm_num, z.property⟩
    have hw : (1/2, w.val) ∈ unitSquare := ⟨by norm_num, w.property⟩
    have hbc : b = c := by
      by_contra ne
      exact disjoint_left.mp (G.disjoint_bands ne) ⟨_, hz, h⟩ ⟨_, hw, rfl⟩
    subst c
    have he := congrArg Prod.snd ((G.band b).embedding hz hw h)
    cases Subtype.ext he
    rfl
  · exact (disjoint_left.mp (G.band_annulus b d)
      ⟨(1/2, z.val), ⟨by norm_num, z.property⟩, h⟩
      ⟨(w.val, 1/2), ⟨⟨w.property.1, w.property.2.le⟩, by norm_num⟩, rfl⟩).elim
  · exact (disjoint_left.mp (G.band_annulus c a)
      ⟨(1/2, w.val), ⟨by norm_num, w.property⟩, h.symm⟩
      ⟨(z.val, 1/2), ⟨⟨z.property.1, z.property.2.le⟩, by norm_num⟩, rfl⟩).elim
  · have hz : (z.val, 1/2) ∈ Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨z.property, by norm_num⟩
    have hw : (w.val, 1/2) ∈ Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨w.property, by norm_num⟩
    have had : a = d := by
      by_contra ne
      exact disjoint_left.mp (G.disjoint_annuli ne)
        ⟨(z.val, 1/2), ⟨⟨hz.1.1, hz.1.2.le⟩, hz.2⟩, h⟩
        ⟨(w.val, 1/2), ⟨⟨hw.1.1, hw.1.2.le⟩, hw.2⟩, rfl⟩
    subst d
    have he := congrArg Prod.fst ((G.annulus a).embedding hz hw h)
    cases Subtype.ext he
    rfl

theorem coreCurve_mem_coupon_iff (p : G.CorePoint) (q : Fin G.coupons) :
    G.coreCurve p.1 p.2 ∈ (G.coupon q).support ↔ G.AttachedAt p q := by
  obtain ⟨b | a, z⟩ := p
  · have hz : (1/2, z.val) ∈ unitSquare := ⟨by norm_num, z.property⟩
    have hb : (G.band b).param (1/2, z.val) ∈ (G.band b).support := ⟨_, hz, rfl⟩
    constructor
    · intro h
      obtain ⟨e, side, i, hi, x, hx, he⟩ := (G.band_coupon b q _).1 ⟨hb, h⟩
      have he' : (x, e.coordinate) ∈ unitSquare :=
        ⟨hx, by cases e <;> norm_num [Base.coordinate]⟩
      exact ⟨e, side, i, (congrArg Prod.snd ((G.band b).embedding he' hz he)).symm, hi⟩
    · rintro ⟨e, side, i, he, hi⟩
      exact ((G.band_coupon b q _).2 ⟨e, side, i, hi, 1/2, hz.1,
        congrArg (fun u ↦ (G.band b).param (1/2, u)) he.symm⟩).2
  · exact ⟨fun h ↦ disjoint_left.mp (G.coupon_annulus q a) h
      ⟨(z.val, 1/2), ⟨⟨z.property.1, z.property.2.le⟩, by norm_num⟩, rfl⟩, False.elim⟩

end RibbonSurface

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- Assemble a standard projection when the surface and all coupon frames have zero depth. -/
def StandardProjection.ofPlanar
    (plane : ∀ p ∈ G.surface.support, p.2.1 = 0)
    (frame : Fin G.surface.coupons → CouponFrame)
    (flat : ∀ q, (frame q).Realizes (G.surface.coupon q))
    (depth : ∀ q, (frame q).depth = 0)
    (disjoint : Pairwise fun p q ↦ Disjoint (frame p).rectangle (frame q).rectangle)
    (bands : ∀ b, (G.surface.band b).IsBlackboard)
    (annuli : ∀ a, (G.surface.annulus a).IsBlackboard)
    (coupons : ∀ q, (G.surface.coupon q).IsBlackboard)
    (regular : ∀ p, G.surface.tangent p ≠ 0) : StandardProjection G := by
  have zeroDepth (p : G.surface.CorePoint) : G.surface.depthCoord p = 0 :=
    plane _ (G.surface.coreCurve_mem_support p)
  have noCross (p q : G.surface.CorePoint) : ¬G.surface.Overcrossing p q := fun h ↦
    (ne_of_lt h.2) ((zeroDepth p).trans (zeroDepth q).symm)
  refine ⟨frame, flat, disjoint, bands, annuli, coupons, regular, ?_,
    fun p q _ h ↦ (noCross p q h).elim, fun p q h ↦ (noCross p q h).elim,
    fun p q h ↦ (noCross p q h).elim, ?_⟩
  · intro p q hp h _
    apply hp
    apply G.surface.coreCurve_injective
    have hx := congrArg Prod.fst h
    have hz := congrArg Prod.snd h
    exact Prod.ext hx (Prod.ext ((zeroDepth p).trans (zeroDepth q).symm) hz)
  · intro p q
    rw [← G.surface.coreCurve_mem_coupon_iff, (flat q).1]
    exact ⟨fun h ↦ ⟨h, (zeroDepth p).trans (depth q).symm⟩, And.left⟩

namespace FlatBox

/-- Frame of a coordinate rectangle at zero depth. -/
def frame (B : FlatBox) : CouponFrame :=
  ⟨B.left, B.right, B.bottom, B.top, 0, B.width_pos, B.height_pos⟩

theorem frame_realizes (B : FlatBox) : B.frame.Realizes ⟨B.rectangle⟩ := by
  constructor
  · ext p
    rw [B.mem_support_iff]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2⟩⟩
  · intro e
    ext p
    rw [B.mem_base_iff]
    cases e <;> rfl

theorem isBlackboard (B : FlatBox) : B.rectangle.IsBlackboard := by
  intro p _
  change 0 < pictureArea (picture (fderiv ℝ B.point p (1, 0)))
    (picture (fderiv ℝ B.point p (0, 1)))
  rw [B.point_fderiv]
  simpa [linear, pictureArea, picture] using mul_pos (sub_pos.mpr B.width_pos)
    (sub_pos.mpr B.height_pos)

end FlatBox

end

end Turaev94.RibbonGraphs
