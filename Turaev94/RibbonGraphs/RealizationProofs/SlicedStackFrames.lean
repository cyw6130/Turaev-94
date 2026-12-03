/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackFraming
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedSeparation

/-!
# Flat coupon frames in a geometric vertical stack

The oriented support of a coupon determines its underlying rectangle. In a
geometric stack both distinguished bases, the depth and width of the frame,
and the complete compressed rectangle follow from the stack matching.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection

noncomputable section

def CouponFrame.compress (F : CouponFrame) (a : ℝ) : CouponFrame :=
  {F with bottom := a + F.bottom/2,top := a + F.top/2,height_pos := by linarith [F.height_pos]}

theorem CouponFrame.mem_compress_rectangle (F : CouponFrame) (a x z : ℝ) :
    (x,z) ∈ (F.compress a).rectangle ↔ (x,2*(z-a)) ∈ F.rectangle := by
  change (_ ∧ a+F.bottom/2 ≤ z ∧ z ≤ a+F.top/2) ↔ _ ∧ F.bottom ≤ 2*(z-a) ∧ 2*(z-a) ≤ F.top
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith

private theorem coupon_support_eq_image (G : RibbonSurface k l) (i : Fin G.coupons) :
    (G.coupon i).support = Prod.fst '' (G.coupon i).orientedSupport := by
  obtain ⟨v,_,_,_,hv,_⟩ := G.orientation
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(_,v _),⟨p,hp,rfl,hv i p hp⟩,rfl⟩
  · rintro ⟨⟨_,w⟩,⟨p,hp,rfl,_⟩,rfl⟩
    exact ⟨p,hp,rfl⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C t u}
    {K : ColoredRibbonSurface C s u} {J : ColoredRibbonSurface C u v}

theorem CompressedCoupon.frame {a : ℝ} {i j} (c : CompressedCoupon G J a i j) {F : CouponFrame}
    (h : F.Realizes (G.surface.coupon i)) : (F.compress a).Realizes (J.surface.coupon j) := by
  have support : (J.surface.coupon j).support = compressHeight a '' (G.surface.coupon i).support := by
    rw [coupon_support_eq_image J.surface j,← c.orientation,coupon_support_eq_image G.surface i,image_image,image_image]
    rfl
  constructor
  · rw [support,h.1]
    ext ⟨x,y,z⟩
    rw [mem_compressHeight_image]
    change ((x,2*(z-a)) ∈ F.rectangle ∧ y = F.depth) ↔ ((x,z) ∈ (F.compress a).rectangle ∧ y = F.depth)
    rw [F.mem_compress_rectangle]
  · intro e
    rw [← c.bases e,h.2 e]
    ext ⟨x,y,z⟩
    rw [mem_compressHeight_image]
    have height : (F.compress a).baseHeight e = a+F.baseHeight e/2 := by cases e <;> rfl
    change (_ ∧ y = F.depth ∧ 2*(z-a) = F.baseHeight e) ↔ _ ∧ y = F.depth ∧ z = (F.compress a).baseHeight e
    rw [height]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith,fun h ↦ by linarith⟩

/-- Blackboard charts force their projected core derivatives to be nonzero even
at a newly joined seam or at the angular cut of an annulus. -/
theorem StackedRepresentative.tangent_ne_zero (S : StackedRepresentative G H K) (D : StandardProjection G) (E : StandardProjection H)
    (p : K.surface.CorePoint) : K.surface.tangent p ≠ 0 := by
  obtain ⟨bands,annuli,_⟩ := S.isBlackboard D E
  let proj := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  obtain ⟨b|a,t⟩ := p
  · let B := K.surface.band b
    let L := fderiv ℝ B.param (1/2,t.val)
    have h := (B.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t.val
      ((hasDerivAt_const t.val (1/2 : ℝ)).prodMk (hasDerivAt_id t.val))
    have hd : K.surface.tangent ⟨.inl b,t⟩ = picture (L (0,1)) := (proj.hasFDerivAt.comp_hasDerivAt _ h).deriv
    have hb := bands b (1/2,t.val) ⟨by norm_num,t.property⟩
    change 0 < pictureArea (picture (L (1,0))) (picture (L (0,1))) at hb
    intro zero
    rw [← hd,zero] at hb
    simp [pictureArea] at hb
  · let B := K.surface.annulus a
    let L := fderiv ℝ B.param (t.val,1/2)
    have h := (B.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t.val
      ((hasDerivAt_id t.val).prodMk (hasDerivAt_const t.val (1/2 : ℝ)))
    have hd : K.surface.tangent ⟨.inr a,t⟩ = picture (L (1,0)) := (proj.hasFDerivAt.comp_hasDerivAt _ h).deriv
    have hb := annuli a (t.val,1/2) ⟨⟨t.property.1,t.property.2.le⟩,by norm_num⟩
    change 0 < pictureArea (picture (L (1,0))) (picture (L (0,1))) at hb
    intro zero
    rw [← hd,zero] at hb
    simp [pictureArea] at hb

/-- A single family of disjoint frames for all coupons in the two halves. -/
theorem StackedRepresentative.exists_frames (S : StackedRepresentative G H K) (D : StandardProjection G) (E : StandardProjection H) :
    ∃ F : Fin K.surface.coupons → CouponFrame, (∀ q, (F q).Realizes (K.surface.coupon q)) ∧
      (Pairwise fun p q ↦ Disjoint (F p).rectangle (F q).rectangle) ∧
      (∀ q, F (S.coupons (.inl q)) = (D.frame q).compress 0) ∧
      ∀ q, F (S.coupons (.inr q)) = (E.frame q).compress (1/2) := by
  let F := Sum.elim (fun q ↦ (D.frame q).compress 0) (fun q ↦ (E.frame q).compress (1/2)) ∘ S.coupons.symm
  have l (q) : F (S.coupons (.inl q)) = (D.frame q).compress 0 := by simp [F]
  have r (q) : F (S.coupons (.inr q)) = (E.frame q).compress (1/2) := by simp [F]
  have disj {A B : CouponFrame} (h : Disjoint A.rectangle B.rectangle) (a : ℝ) :
      Disjoint (A.compress a).rectangle (B.compress a).rectangle := by
    apply disjoint_left.mpr
    rintro ⟨x,z⟩ hx hy
    exact disjoint_left.mp h ((A.mem_compress_rectangle ..).mp hx) ((B.mem_compress_rectangle ..).mp hy)
  have cross (q p) : Disjoint ((D.frame q).compress 0).rectangle ((E.frame p).compress (1/2)).rectangle := by
    apply disjoint_left.mpr
    rintro ⟨x,z⟩ h k
    have lo := ((D.frame q).mem_compress_rectangle ..).mp h |>.2.2
    have hi := ((E.frame p).mem_compress_rectangle ..).mp k |>.2.1
    have hq : (D.frame q).top < 1 := ((Event.coupon q).heights_interior D trivial).2.2
    have hp : 0 < (E.frame p).bottom := ((Event.coupon p).heights_interior E trivial).1.1
    linarith
  refine ⟨F,?_,?_,l,r⟩
  · intro q
    obtain ⟨q|q,rfl⟩ := S.coupons.surjective q
    · rw [l]; exact (S.lower_coupon q).frame (D.flat q)
    · rw [r]; exact (S.upper_coupon q).frame (E.flat q)
  · intro p q hn
    obtain ⟨p|p,rfl⟩ := S.coupons.surjective p <;> obtain ⟨q|q,rfl⟩ := S.coupons.surjective q
    · rw [l,l]; exact disj (D.disjoint_frames (fun h ↦ hn (congrArg (fun q ↦ S.coupons (.inl q)) h))) _
    · rw [l,r]; exact cross ..
    · rw [r,l]; exact (cross ..).symm
    · rw [r,r]; exact disj (E.disjoint_frames (fun h ↦ hn (congrArg (fun q ↦ S.coupons (.inr q)) h))) _

end

end Turaev94.RibbonGraphs
