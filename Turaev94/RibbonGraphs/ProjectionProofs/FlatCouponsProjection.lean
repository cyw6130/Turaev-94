/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Planar
public import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding
public import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardStability
import Mathlib.Tactic.Linarith

/-!
# Projection of the elementary coupon

The elementary coupon already lies in the picture plane. Its only event is its coupon,
regardless of the arities, core directions and color on the rectangle.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection

noncomputable section

/-- When the cores lie at the depth of a flat coupon, its projected contacts are exactly
its marked band ends. -/
theorem CouponFrame.contacts_iff_of_depth {k l : ℕ} {G : RibbonSurface k l}
    {F : CouponFrame} {q : Fin G.coupons} (hF : F.Realizes (G.coupon q)) (p : G.CorePoint)
    (hd : G.depthCoord p = F.depth) : G.location p ∈ F.rectangle ↔ G.AttachedAt p q := by
  have iffSupport : G.location p ∈ F.rectangle ↔ G.coreCurve p.1 p.2.val ∈ (G.coupon q).support := by
    rw [hF.1]
    exact ⟨fun h ↦ ⟨h,hd⟩, And.left⟩
  rw [iffSupport]
  obtain ⟨b | a, u⟩ := p
  · have hu : u.val ∈ Icc (0 : ℝ) 1 := u.property
    have hmid : ((1/2 : ℝ), u.val) ∈ unitSquare := ⟨by norm_num,hu⟩
    have hb : G.coreCurve (.inl b) u.val ∈ (G.band b).support := ⟨_,hmid,rfl⟩
    constructor
    · intro h
      obtain ⟨e,side,i,inc,x,hx,eq⟩ := (G.band_coupon b q _).1 ⟨hb,h⟩
      have hbase : (x,e.coordinate) ∈ unitSquare :=
        ⟨hx,by cases e <;> norm_num [Base.coordinate]⟩
      exact ⟨e,side,i,congrArg Prod.snd ((G.band b).embedding hmid hbase eq.symm),inc⟩
    · rintro ⟨e,side,i,he,inc⟩
      exact ((G.band_coupon b q _).2 ⟨e,side,i,inc,1/2,by norm_num,
        congrArg (fun v ↦ (G.band b).param (1/2,v)) he.symm⟩).2
  · have ha : G.coreCurve (.inr a) u.val ∈ (G.annulus a).support :=
      ⟨(u.val,1/2),⟨⟨u.property.1,u.property.2.le⟩,by norm_num⟩,rfl⟩
    exact ⟨fun h ↦ disjoint_left.mp (G.coupon_annulus q a) h ha, False.elim⟩

namespace ElementaryCoupon

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t)

theorem depthCoord_eq_zero (p : (coloredSurface s t f).surface.CorePoint) :
    (coloredSurface s t f).surface.depthCoord p = 0 := by
  obtain ⟨b|a,u⟩ := p
  · exact congrArg (fun v : Space ↦ v.2.1) ((boxes (finSumFinEquiv.symm b)).point_apply (1/2) u.val)
  · exact a.elim0

theorem height_regular (p : (coloredSurface s t f).surface.CorePoint) :
    0 < deriv ((coloredSurface s t f).surface.heightFunction p.1) p.2.val ∧
      0 < ((coloredSurface s t f).surface.tangent p).2 := by
  obtain ⟨b|a,u⟩ := p
  · let B := boxes (finSumFinEquiv.symm b)
    let curve (w : ℝ) := (B.left+(B.right-B.left)*(1/2), B.bottom+(B.top-B.bottom)*w)
    have he : (coloredSurface s t f).surface.projectedCore (.inl b) = curve := by
      funext w
      exact congrArg picture (B.point_apply (1/2) w)
    have dh := ((hasDerivAt_id u.val).const_mul (B.top-B.bottom)).const_add B.bottom
    have dh' : HasDerivAt (fun w ↦ B.bottom + (B.top-B.bottom)*w) (B.top-B.bottom) u.val := by
      simpa only [id_eq, mul_one] using dh
    have dc := (hasDerivAt_const u.val (B.left+(B.right-B.left)*(1/2))).prodMk dh'
    change 0 < deriv (fun w ↦ ((coloredSurface s t f).surface.projectedCore (.inl b) w).2) u.val ∧
      0 < (deriv ((coloredSurface s t f).surface.projectedCore (.inl b)) u.val).2
    rw [he]
    exact ⟨dh'.deriv ▸ sub_pos.mpr B.height_pos, dc.deriv ▸ sub_pos.mpr B.height_pos⟩
  · exact a.elim0

/-- Standard-position projection for the coupon with arbitrary prescribed morphism. -/
def standardProjection : StandardProjection (coloredSurface s t f) where
  frame _ := (couponBox s.length t.length).frame
  flat _ := (couponBox s.length t.length).frame_realizes
  disjoint_frames i j h := (h (Subsingleton.elim (α := Fin 1) i j)).elim
  band_blackboard b := SmoothPatch.isBlackboard_iff_positivelyOriented _ |>.mpr
    (boxes (finSumFinEquiv.symm b)).positivelyOriented
  coupon_blackboard _ := SmoothPatch.isBlackboard_iff_positivelyOriented _ |>.mpr
    (couponBox s.length t.length).positivelyOriented
  annulus_blackboard a := a.elim0
  regular p he := (height_regular f p).2.ne' (congrArg Prod.snd he)
  separated_depth := fun _ _ h eq ↦ (coloredSurface s t f).surface.depthCoord_ne_of_location_eq h eq
  double_points p q _ h := (lt_irrefl (0 : ℝ) (show 0 < 0 by simpa only [depthCoord_eq_zero] using h.2)).elim
  transverse p q h := (lt_irrefl (0 : ℝ) (show 0 < 0 by simpa only [depthCoord_eq_zero] using h.2)).elim
  interior_crossings p q h := (lt_irrefl (0 : ℝ) (show 0 < 0 by simpa only [depthCoord_eq_zero] using h.2)).elim
  coupon_contacts p _ := CouponFrame.contacts_iff_of_depth (couponBox _ _).frame_realizes p (depthCoord_eq_zero f p)

private theorem occurs_iff (e : Event (coloredSurface s t f)) :
    e.Occurs ↔ e = .coupon (0 : Fin 1) := by
  cases e with
  | coupon q => exact ⟨fun _ ↦ congrArg Event.coupon (Subsingleton.elim (α := Fin 1) q 0),fun _ ↦ trivial⟩
  | crossing p q =>
    refine ⟨fun h ↦ ?_,fun h ↦ by cases h⟩
    exact (lt_irrefl (0 : ℝ) (show 0 < 0 by simpa only [depthCoord_eq_zero] using h.2)).elim
  | minimum p | maximum p =>
    exact ⟨fun h ↦ ((height_regular f p).1.ne' h.2.deriv_eq_zero).elim,fun h ↦ by cases h⟩

theorem isGeneric_standardProjection : (standardProjection f).IsGeneric where
  finite := (finite_singleton (.coupon (0 : Fin 1))).subset fun e he ↦ (occurs_iff f e).mp he
  isolated e g he hg h := (h (((occurs_iff f e).mp he).trans ((occurs_iff f g).mp hg).symm)).elim
  critical_extremum p h := ((height_regular f p).2.ne' h).elim
  min_nondegenerate p h := ((height_regular f p).1.ne' h.2.deriv_eq_zero).elim
  max_nondegenerate p h := ((height_regular f p).1.ne' h.2.deriv_eq_zero).elim

private theorem ne_center_height (p : (coloredSurface s t f).surface.CorePoint) :
    ((coloredSurface s t f).surface.location p).2 ≠ (1/2 : ℝ) := by
  obtain ⟨b|a,u⟩ := p
  · have hu : u.val ∈ Icc (0 : ℝ) 1 := u.property
    let B := boxes (finSumFinEquiv.symm b)
    have he := congrArg (fun v : Space ↦ v.2.2) (B.point_apply (1/2) u.val)
    change (B.point (1/2,u.val)).2.2 ≠ 1/2
    rw [he]
    dsimp only
    unfold B
    rcases finSumFinEquiv.symm b with i|j <;> dsimp [boxes, bandBox] <;> linarith [hu.1,hu.2]
  · exact a.elim0

def centerCut (R : Set ℝ) : CutContext (coloredSurface s t f)
    (((couponBox s.length t.length).bottom + (couponBox s.length t.length).top)/2) R where
  points := []
  ordered := .nil
  regular _ h := (List.not_mem_nil h).elim
  complete p := by
    have h := ne_center_height f p
    norm_num [couponBox]
    exact fun hz ↦ (h hz).elim

def couponSlice : HorizontalSlice (standardProjection f) where
  feature := .coupon (0 : Fin 1)
  leftContext := centerCut f _
  rightContext := centerCut f _

/-- Complete single-event slicing of the embedded elementary coupon. -/
def slicedProjection : (standardProjection f).SlicedProjection := by
  let S := couponSlice f
  have hb : S.bottom = s := by
    change ([] ++ (directedSurface s t).couponBoundary (bandColor s t) (0 : Fin 1) .bottom) ++ [] = s
    simpa only [List.nil_append, List.append_nil] using lowerColors s t 0
  have ht : S.top = t := by
    change ([] ++ (directedSurface s t).couponBoundary (bandColor s t) (0 : Fin 1) .top) ++ [] = t
    simpa only [List.nil_append, List.append_nil] using upperColors s t 0
  have one : ∃ v : Slices (standardProjection f) s t, v.events = [.coupon (0 : Fin 1)] := by
    suffices ∃ v : Slices (standardProjection f) S.bottom S.top, v.events = [.coupon (0 : Fin 1)] by
      rwa [hb,ht] at this
    exact ⟨.step S (.vertical S.top),rfl⟩
  choose v hv using one
  exact ⟨isGeneric_standardProjection f,v,fun e ↦ by rw [hv, List.mem_singleton, occurs_iff],
    by rw [hv]; simp⟩

end ElementaryCoupon

end

end Turaev94.RibbonGraphs
