/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightSurface
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedFeature
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Increasing changes of height in a standard projection

A change of height takes rectangles to rectangles, fixes the full horizontal
coordinate and preserves depth. Its positive derivative rescales the vertical
component of every tangent and the oriented picture area.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightShift.Deformation

open Set CategoryTheory StandardProjection
open scoped ContDiff

noncomputable section

variable (I : Deformation)
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- The colored graph after the motion. Band, annulus and coupon indices stay fixed. -/
abbrev graph := I.mapColoredSurface G I.collared

theorem strictMono : StrictMono I.heightMap := strictMono_of_deriv_pos I.speed

def frame (F : CouponFrame) : CouponFrame :=
  {F with bottom := I.heightMap F.bottom, top := I.heightMap F.top, height_pos := I.strictMono F.height_pos}

theorem height_interval {a b z : ℝ} : I.heightMap z ∈ Icc (I.heightMap a) (I.heightMap b) ↔ z ∈ Icc a b :=
  and_congr I.strictMono.le_iff_le I.strictMono.le_iff_le

theorem image_frame {F : CouponFrame} {P : Coupon} (hs : P.support ⊆ slab) (h : F.Realizes P) :
    (I.frame F).Realizes (I.mapCoupon P hs) := by
  constructor
  · rw [show (I.mapCoupon P hs).support = _ from I.mapPatch_support P.toSmoothPatch hs,h.1]
    ext p
    constructor
    · rintro ⟨p,⟨⟨hx,hz⟩,hy⟩,rfl⟩
      rw [I.endpoint_eq]
      exact ⟨⟨hx,I.height_interval.mpr hz⟩,hy⟩
    · rintro ⟨⟨hx,hz⟩,hy⟩
      obtain ⟨z,he,eq⟩ := intermediate_value_Icc F.height_pos.le I.smooth_heightMap.continuous.continuousOn hz
      exact ⟨(p.1,p.2.1,z),⟨⟨hx,he⟩,hy⟩,(I.endpoint_eq _).trans (Prod.ext rfl (Prod.ext rfl eq))⟩
  · intro e
    rw [show (I.mapCoupon P hs).base e = _ from I.mapPatch_base _ hs e,h.2 e]
    have hb : (I.frame F).baseHeight e = I.heightMap (F.baseHeight e) := by cases e <;> rfl
    ext p
    constructor
    · rintro ⟨p,⟨hx,hy,hz⟩,rfl⟩
      rw [I.endpoint_eq]
      exact ⟨hx,hy,hb.symm ▸ congrArg I.heightMap hz⟩
    · rintro ⟨hx,hy,hz⟩
      exact ⟨(p.1,p.2.1,F.baseHeight e),⟨hx,hy,rfl⟩,(I.endpoint_eq _).trans
        (Prod.ext rfl (Prod.ext rfl (hb.symm.trans hz.symm)))⟩

private theorem fderiv_endpoint (p v : Space) : fderiv ℝ I.endpoint p v = (v.1,v.2.1,deriv I.heightMap p.2.2*v.2.2) := by
  let Y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hz := (I.smooth_heightMap.differentiable (by decide) p.2.2).hasDerivAt.comp_hasFDerivAt p Z.hasFDerivAt
  rw [funext I.endpoint_eq]
  have he := (hasFDerivAt_fst (p := p)).prodMk (Y.hasFDerivAt.prodMk hz)
  rw [show fderiv ℝ (fun x : Space ↦ (x.1,x.2.1,I.heightMap x.2.2)) p = _ from he.fderiv]
  simp [Y,Z,mul_comm]

theorem mapPatch_isBlackboard {P : SmoothPatch} (hs : P.support ⊆ slab) (h : P.IsBlackboard) :
    (I.mapPatch P hs).IsBlackboard := by
  intro p hp
  change 0 < pictureArea (picture (fderiv ℝ (I.endpoint ∘ P.param) p (1,0)))
    (picture (fderiv ℝ (I.endpoint ∘ P.param) p (0,1)))
  rw [fderiv_comp p (I.differentiable_endpoint _) (P.smooth.differentiable (by decide) _)]
  simp only [ContinuousLinearMap.comp_apply,I.fderiv_endpoint,picture,pictureArea]
  have hb := mul_pos (I.speed (P.param p).2.2) (h p hp)
  dsimp only [picture,pictureArea] at hb
  linarith only [hb]

theorem coreCurve (r : G.surface.Strand) (z : ℝ) : (I.graph G).surface.coreCurve r z =
    I.endpoint (G.surface.coreCurve r z) := by cases r <;> rfl

/-- Core parameters keep their real coordinate and their band or annulus index. -/
def points : G.surface.CorePoint ≃ (I.graph G).surface.CorePoint where
  toFun p := ⟨p.1,p.2.val,by obtain ⟨b|a,t⟩ := p <;> exact t.property⟩
  invFun p := ⟨p.1,p.2.val,by obtain ⟨b|a,t⟩ := p <;> exact t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem interior (p : G.surface.CorePoint) :
    (I.graph G).surface.InteriorParameter (I.points G p) ↔ G.surface.InteriorParameter p := by
  obtain ⟨b|a,t⟩ := p <;> rfl

theorem location (p : G.surface.CorePoint) : (I.graph G).surface.location (I.points G p) =
    ((G.surface.location p).1,I.heightMap (G.surface.location p).2) := congrArg picture
      ((I.coreCurve G p.1 p.2.val).trans (I.endpoint_eq _))

theorem depthCoord (p : G.surface.CorePoint) : (I.graph G).surface.depthCoord (I.points G p) = G.surface.depthCoord p :=
  by
    have h := (I.coreCurve G p.1 p.2.val).trans (I.endpoint_eq _)
    have e := congrArg (fun x : Space ↦ x.2.1) h
    exact e

theorem heightFunction (r : G.surface.Strand) : (I.graph G).surface.heightFunction r = I.heightMap ∘ G.surface.heightFunction r :=
  funext fun z ↦ congrArg (fun p : Space ↦ p.2.2) ((I.coreCurve G r z).trans (I.endpoint_eq _))

theorem tangent (p : G.surface.CorePoint) : (I.graph G).surface.tangent (I.points G p) =
    ((G.surface.tangent p).1,deriv I.heightMap (G.surface.location p).2*(G.surface.tangent p).2) := by
  have he : (I.graph G).surface.projectedCore p.1 = fun z ↦ ((G.surface.projectedCore p.1 z).1,
      I.heightMap (G.surface.projectedCore p.1 z).2) := funext fun z ↦ congrArg picture
        ((I.coreCurve G p.1 z).trans (I.endpoint_eq _))
  have h := ((G.surface.smooth_projectedCore p.1).differentiable (by decide) p.2.val).hasDerivAt
  change deriv ((I.graph G).surface.projectedCore p.1) p.2.val = _
  rw [he]
  exact (HasDerivAt.prodMk h.fst (((I.smooth_heightMap.differentiable (by decide) _).hasDerivAt).comp _ h.snd)).deriv

theorem location_eq_iff (p q : G.surface.CorePoint) :
    (I.graph G).surface.location (I.points G p) = (I.graph G).surface.location (I.points G q) ↔ G.surface.location p = G.surface.location q := by
  rw [I.location,I.location,Prod.mk.injEq,I.strictMono.injective.eq_iff]
  exact ⟨fun h ↦ Prod.ext h.1 h.2,fun h ↦ ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem overcrossing_iff (p q : G.surface.CorePoint) :
    (I.graph G).surface.Overcrossing (I.points G p) (I.points G q) ↔ G.surface.Overcrossing p q := by
  rw [RibbonSurface.Overcrossing,RibbonSurface.Overcrossing,I.location_eq_iff,I.depthCoord,I.depthCoord]

def projection (D : StandardProjection G) : StandardProjection (I.graph G) where
  frame q := I.frame (D.frame q)
  flat q := I.image_frame _ (D.flat q)
  disjoint_frames p q hn := by
    apply disjoint_left.mpr
    rintro ⟨x,z⟩ ⟨hp,hz⟩ ⟨hq,hw⟩
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (D.frame p).height_pos.le
      I.smooth_heightMap.continuous.continuousOn hz
    exact disjoint_left.mp (D.disjoint_frames hn)
      (show (x,t) ∈ (D.frame p).rectangle from ⟨hp,ht⟩) ⟨hq,I.height_interval.mp (e ▸ hw)⟩
  band_blackboard b := I.mapPatch_isBlackboard
    (fun p hp ↦ G.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨b,hp⟩)))) (D.band_blackboard b)
  annulus_blackboard b := I.mapPatch_isBlackboard
    (fun p hp ↦ G.surface.in_slab p (.inl (.inr (mem_iUnion.mpr ⟨b,hp⟩)))) (D.annulus_blackboard b)
  coupon_blackboard b := I.mapPatch_isBlackboard
    (fun p hp ↦ G.surface.in_slab p (.inr (mem_iUnion.mpr ⟨b,hp⟩))) (D.coupon_blackboard b)
  regular p := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    rw [I.tangent]
    intro h
    have hz : deriv I.heightMap (G.surface.location p).2 * (G.surface.tangent p).2 = 0 := congrArg Prod.snd h
    have hx : (G.surface.tangent p).1 = 0 := congrArg Prod.fst h
    exact D.regular p (Prod.ext hx ((mul_eq_zero.mp hz).resolve_left (I.speed _).ne'))
  separated_depth p q hn he := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    obtain ⟨q,rfl⟩ := (I.points G).surjective q
    rw [I.depthCoord,I.depthCoord]
    exact D.separated_depth p q (fun e ↦ hn (congrArg (I.points G) e)) ((I.location_eq_iff G p q).mp he)
  double_points p q r he hr := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    obtain ⟨q,rfl⟩ := (I.points G).surjective q
    obtain ⟨r,rfl⟩ := (I.points G).surjective r
    exact (D.double_points p q r ((I.overcrossing_iff G p q).mp he) ((I.location_eq_iff G r p).mp hr)).imp
      (congrArg (I.points G)) (congrArg (I.points G))
  transverse p q he := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    obtain ⟨q,rfl⟩ := (I.points G).surjective q
    have h := (I.overcrossing_iff G p q).mp he
    have hz := congrArg Prod.snd h.1
    rw [I.tangent,I.tangent]
    dsimp only [pictureArea]
    rw [hz]
    have e := mul_ne_zero (I.speed (G.surface.location q).2).ne' (D.transverse p q h)
    dsimp only [pictureArea] at e
    intro h'
    apply e
    linear_combination h'
  interior_crossings p q h := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    obtain ⟨q,rfl⟩ := (I.points G).surjective q
    rw [I.interior,I.interior]
    exact D.interior_crossings p q ((I.overcrossing_iff G p q).mp h)
  coupon_contacts p q := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    rw [I.location]
    change (_ ∧ I.heightMap _ ∈ Icc (I.heightMap _) (I.heightMap _)) ↔ _
    rw [I.height_interval]
    obtain ⟨b|a,t⟩ := p <;> exact D.coupon_contacts _ q

end

end Turaev94.RibbonGraphs.HeightShift.Deformation
