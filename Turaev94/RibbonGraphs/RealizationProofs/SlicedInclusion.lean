/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedLateral

/-!
# The two picture regions of a lateral inclusion

Every core parameter of a juxtaposition comes from one of its two inputs.
The separating sheet prevents coincidences between the pictures of points
from different inputs, including any two points of coupon rectangles.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection RibbonSurface
open scoped ContDiff

noncomputable section

theorem CouponFrame.picture_support {F : CouponFrame} {P : Coupon} (h : F.Realizes P) :
    picture '' P.support = F.rectangle := by
  rw [h.1]
  ext u
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.1
  · intro hu
    exact ⟨(u.1,F.depth,u.2),⟨hu,rfl⟩,rfl⟩

theorem picture_lateralShift_eq_iff {a : ℝ → ℝ} {p q : Space} :
    picture (lateralShift a p) = picture (lateralShift a q) ↔ picture p = picture q := by
  change (p.1 + a p.2.2,p.2.2) = (q.1 + a q.2.2,q.2.2) ↔ (p.1,p.2.2) = (q.1,q.2.2)
  simp only [Prod.mk.injEq]
  constructor <;> rintro ⟨h,z⟩ <;> simp_all

theorem LateralPlacement.pictures_ne {G : RibbonSurface k l} {H : RibbonSurface m n}
    (P : LateralPlacement G H) {p q : Space} (hp : p ∈ G.support) (hq : q ∈ H.support) :
    picture (lateralShift P.leftShift p) ≠ picture (lateralShift P.rightShift q) := by
  intro he
  have hx := congrArg Prod.fst he
  have hz := congrArg (fun x : ℝ × ℝ ↦ x.2) he
  change p.2.2 = q.2.2 at hz
  exact ((P.left_side p hp).trans (hz ▸ P.right_side q hq)).ne hx

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v r z : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {J : ColoredRibbonSurface C r z}

namespace LateralInclusion

variable {a : ℝ → ℝ} {i : Fin G.surface.bands → Fin J.surface.bands} {j : Fin G.surface.annuli → Fin J.surface.annuli}
    {k : Fin G.surface.coupons → Fin J.surface.coupons} (I : LateralInclusion G J a i j k)

include I

theorem coreCurve_point (p : G.surface.CorePoint) :
    J.surface.coreCurve (mapCorePoint i j p).1 (mapCorePoint i j p).2 =
      lateralShift a (G.surface.coreCurve p.1 p.2) := by
  obtain ⟨b|b,t⟩ := p
  · exact I.coreCurve (.inl b) t.property
  · exact I.coreCurve (.inr b) ⟨t.property.1,t.property.2.le⟩

theorem coupon_support (q : Fin G.surface.coupons) :
    (J.surface.coupon (k q)).support = lateralShift a '' (G.surface.coupon q).support := by
  change _ '' unitSquare = lateralShift a '' (_ '' unitSquare)
  rw [image_image]
  exact image_congr (fun p hp ↦ I.coupon q p hp)

theorem location_eq_iff (p q : G.surface.CorePoint) :
    J.surface.location (mapCorePoint i j p) = J.surface.location (mapCorePoint i j q) ↔
      G.surface.location p = G.surface.location q := by
  change picture _ = picture _ ↔ picture _ = picture _
  rw [I.coreCurve_point,I.coreCurve_point,picture_lateralShift_eq_iff]

omit I in
theorem interior_map_iff (p : G.surface.CorePoint) :
    J.surface.InteriorParameter (mapCorePoint i j p) ↔ G.surface.InteriorParameter p := by
  obtain ⟨b|b,t⟩ := p <;> rfl

theorem regular_map (ha : ContDiff ℝ ∞ a) (D : StandardProjection G) (p : G.surface.CorePoint) :
    J.surface.tangent (mapCorePoint i j p) ≠ 0 := by
  rw [I.tangent ha]
  intro h
  have hz := congrArg Prod.snd h
  change (G.surface.tangent p).2 = 0 at hz
  have hx := congrArg Prod.fst h
  change (G.surface.tangent p).1+_*_ = 0 at hx
  rw [hz,mul_zero,add_zero] at hx
  exact D.regular p (Prod.ext hx hz)

theorem contact_of_picture {D : StandardProjection G} (p : G.surface.CorePoint) (q : Fin G.surface.coupons)
    (h : J.surface.location (mapCorePoint i j p) ∈ picture '' (J.surface.coupon (k q)).support) :
    J.surface.AttachedAt (mapCorePoint i j p) (k q) := by
  rw [I.coupon_support] at h
  obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := h
  change picture (lateralShift a w) = picture (J.surface.coreCurve _ _) at he
  rw [I.coreCurve_point,picture_lateralShift_eq_iff] at he
  have hw' := mem_image_of_mem picture hw
  rw [CouponFrame.picture_support (D.flat q)] at hw'
  rw [he] at hw'
  have hin := (D.coupon_contacts p q).mp hw'
  rw [← G.surface.coreCurve_mem_coupon_iff] at hin
  rw [← J.surface.coreCurve_mem_coupon_iff,I.coreCurve_point,I.coupon_support]
  exact mem_image_of_mem _ hin

end LateralInclusion

namespace Juxtaposition

variable {K : ColoredRibbonSurface C (s++u) (t++v)} (T : Juxtaposition G H K)

def leftPoint := mapCorePoint (J := K.surface) (G := G.surface) (T.bands ∘ Sum.inl) (T.annuli ∘ Sum.inl)
def rightPoint := mapCorePoint (J := K.surface) (G := H.surface) (T.bands ∘ Sum.inr) (T.annuli ∘ Sum.inr)

theorem point_cases (p : K.surface.CorePoint) : (∃ q, p = T.leftPoint q) ∨ (∃ q, p = T.rightPoint q) := by
  obtain ⟨i|i,t⟩ := p
  · obtain ⟨b|b,rfl⟩ := T.bands.surjective i
    · exact .inl ⟨⟨.inl b,t⟩,rfl⟩
    · exact .inr ⟨⟨.inl b,t⟩,rfl⟩
  · obtain ⟨b|b,rfl⟩ := T.annuli.surjective i
    · exact .inl ⟨⟨.inr b,t⟩,rfl⟩
    · exact .inr ⟨⟨.inr b,t⟩,rfl⟩

theorem location_ne (p : G.surface.CorePoint) (q : H.surface.CorePoint) :
    K.surface.location (T.leftPoint p) ≠ K.surface.location (T.rightPoint q) := by
  change picture (K.surface.coreCurve _ _) ≠ picture (K.surface.coreCurve _ _)
  unfold leftPoint rightPoint
  rw [T.left.coreCurve_point,T.right.coreCurve_point]
  exact T.placement.pictures_ne (G.surface.coreCurve_mem_support p) (H.surface.coreCurve_mem_support q)

theorem crossing_cases {p q : K.surface.CorePoint} (h : K.surface.Overcrossing p q) :
    (∃ x y, p = T.leftPoint x ∧ q = T.leftPoint y ∧ G.surface.Overcrossing x y) ∨
    (∃ x y, p = T.rightPoint x ∧ q = T.rightPoint y ∧ H.surface.Overcrossing x y) := by
  rcases T.point_cases p with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases T.point_cases q with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact .inl ⟨x,y,rfl,rfl,(T.left.overcrossing_iff x y).mp h⟩
  · exact (T.location_ne x y h.1).elim
  · exact (T.location_ne y x h.1.symm).elim
  · exact .inr ⟨x,y,rfl,rfl,(T.right.overcrossing_iff x y).mp h⟩

end Juxtaposition

end

end Turaev94.RibbonGraphs
