/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedSeparation

/-!
# Horizontal ranges of a laterally transported event

A shear preserves the complete horizontal section of a flat coupon by
translation, including its two endpoints at its central height. These
endpoints and those of a core event lie on the corresponding side of the
separating sheet.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection RibbonSurface
noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v r w : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {J : ColoredRibbonSurface C r w}

def StandardProjection.Event.center (D : StandardProjection G) (e : Event G) := (e.lower D + e.upper D)/2

private theorem middle_mem (F : CouponFrame) : (F.bottom+F.top)/2 ∈ Icc F.bottom F.top :=
  ⟨by linarith [F.height_pos],by linarith [F.height_pos]⟩

namespace LateralInclusion

variable {a : ℝ → ℝ} {i j k} (I : LateralInclusion G J a i j k) (D : StandardProjection G) (P : StandardProjection J)
include I

theorem coupon_section (q : Fin G.surface.coupons) (x z : ℝ) :
    (x+a z,z) ∈ (P.frame (k q)).rectangle ↔ (x,z) ∈ (D.frame q).rectangle := by
  rw [← CouponFrame.picture_support (P.flat _),I.coupon_support,← CouponFrame.picture_support (D.flat _),image_image]
  constructor
  · rintro ⟨p,hp,he⟩
    have hz := congrArg Prod.snd he
    have hx := congrArg Prod.fst he
    change p.2.2 = z at hz
    change p.1 + a p.2.2 = x + a z at hx
    rw [hz,add_left_inj] at hx
    exact ⟨p,hp,Prod.ext hx hz⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp,congrArg (fun v : ℝ × ℝ ↦ (v.1+a v.2,v.2)) he⟩

theorem coupon_levels (q : Fin G.surface.coupons) :
    (P.frame (k q)).bottom = (D.frame q).bottom ∧ (P.frame (k q)).top = (D.frame q).top := by
  let F := D.frame q
  let K := P.frame (k q)
  have eq (z : ℝ) : z ∈ Icc F.bottom F.top ↔ z ∈ Icc K.bottom K.top := by
    constructor
    · intro h
      exact ((I.coupon_section D P q F.left z).mpr ⟨⟨le_rfl,F.width_pos.le⟩,h⟩).2
    · intro h
      have hp : (K.left-a z+a z,z) ∈ K.rectangle := by
        rw [sub_add_cancel]; exact ⟨⟨le_rfl,K.width_pos.le⟩,h⟩
      exact ((I.coupon_section D P q _ z).mp hp).2
  exact ⟨le_antisymm ((eq _).mp ⟨le_rfl,F.height_pos.le⟩).1 ((eq _).mpr ⟨le_rfl,K.height_pos.le⟩).1,
    le_antisymm ((eq _).mpr ⟨K.height_pos.le,le_rfl⟩).2 ((eq _).mp ⟨F.height_pos.le,le_rfl⟩).2⟩

theorem coupon_edges (q : Fin G.surface.coupons) {z : ℝ} (hz : z ∈ Icc (D.frame q).bottom (D.frame q).top) :
    (P.frame (k q)).left = (D.frame q).left + a z ∧ (P.frame (k q)).right = (D.frame q).right + a z := by
  let F := D.frame q
  let K := P.frame (k q)
  have hz' : z ∈ Icc K.bottom K.top := by rw [(I.coupon_levels D P q).1,(I.coupon_levels D P q).2]; exact hz
  have inc (x : ℝ) (hx : x ∈ Icc F.left F.right) := ((I.coupon_section D P q x z).mpr ⟨hx,hz⟩).1
  have rev (x : ℝ) (hx : x ∈ Icc K.left K.right) : x-a z ∈ Icc F.left F.right := by
    apply And.left ((I.coupon_section D P q (x-a z) z).mp _)
    rw [sub_add_cancel]
    exact ⟨hx,hz'⟩
  exact ⟨le_antisymm (inc _ ⟨le_rfl,F.width_pos.le⟩).1 (by linarith [(rev _ ⟨le_rfl,K.width_pos.le⟩).1]),
    le_antisymm (by linarith [(rev _ ⟨K.width_pos.le,le_rfl⟩).2]) (inc _ ⟨F.width_pos.le,le_rfl⟩).2⟩

theorem event_center (e : Event G) : (mapDiagramEvent i j k e).center P = e.center D := by
  have h := I.event_levels D P (I.coupon_levels D P) e
  rw [Event.center,Event.center,h.1,h.2]

theorem event_edges (e : Event G) :
    (mapDiagramEvent i j k e).left P = e.left D + a (e.center D) ∧
    (mapDiagramEvent i j k e).right P = e.right D + a (e.center D) := by
  cases e with
  | coupon q => exact I.coupon_edges D P q (middle_mem _)
  | minimum p | maximum p | crossing p _ =>
    have h := congrArg Prod.fst (I.location p)
    simpa only [mapDiagramEvent,Event.center,Event.left,Event.right,Event.lower,Event.upper,add_self_div_two] using And.intro h h

end LateralInclusion

theorem StandardProjection.Event.exists_edge_points (D : StandardProjection G) (e : Event G) :
    ∃ p ∈ G.surface.support, ∃ q ∈ G.surface.support, picture p = (e.left D,e.center D) ∧
      picture q = (e.right D,e.center D) := by
  cases e with
  | minimum p | maximum p | crossing p _ =>
    refine ⟨_,G.surface.coreCurve_mem_support p,_,G.surface.coreCurve_mem_support p,?_⟩
    simp only [Event.center,Event.left,Event.right,Event.lower,Event.upper,add_self_div_two]
    exact ⟨rfl,rfl⟩
  | coupon q =>
    let F := D.frame q
    let z := (F.bottom+F.top)/2
    have mem (x : ℝ) (h : x ∈ Icc F.left F.right) : (x,F.depth,z) ∈ G.surface.support := by
      apply Or.inr (mem_iUnion.mpr ⟨q,?_⟩)
      rw [(D.flat q).1]
      exact ⟨⟨h,middle_mem F⟩,rfl⟩
    exact ⟨_,mem F.left ⟨le_rfl,F.width_pos.le⟩,_,mem F.right ⟨F.width_pos.le,le_rfl⟩,rfl,rfl⟩

end

end Turaev94.RibbonGraphs
