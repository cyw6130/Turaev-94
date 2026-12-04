/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedTensorRealization
import Turaev94.KirbyCalculus.InvarianceProofs.ClosedGraphTransport

/-!
# Slicing two closed diagrams in separated strips

Use the same collared horizontal translation on both graphs. It moves the
chosen vertical divider to the standard divider of a lateral placement.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection Set LateralPlacement
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G} {E : StandardProjection H}

private theorem coupon_height_mem (D : StandardProjection G) (q : Fin G.surface.coupons)
    {z : ℝ} (hz : z ∈ Icc (D.frame q).bottom (D.frame q).top) :
    ∃ p ∈ G.surface.support, p.2.2 = z := by
  let f := D.frame q
  refine ⟨(f.left,f.depth,z),G.surface.coupon_subset q ?_,rfl⟩
  rw [(D.flat q).1]
  exact ⟨⟨⟨le_rfl,f.width_pos.le⟩,hz⟩,rfl⟩

private theorem event_extents (D : StandardProjection G) (e : Event G) :
    (∃ p ∈ G.surface.support, p.2.2 = e.lower D) ∧ ∃ p ∈ G.surface.support, p.2.2 = e.upper D := by
  cases e with
  | minimum p | maximum p | crossing p _ =>
    exact ⟨⟨_,G.surface.coreCurve_mem_support p,rfl⟩,⟨_,G.surface.coreCurve_mem_support p,rfl⟩⟩
  | coupon q =>
    exact ⟨coupon_height_mem D q ⟨le_rfl,(D.frame q).height_pos.le⟩,
      coupon_height_mem D q ⟨(D.frame q).height_pos.le,le_rfl⟩⟩

/-- Slice a simultaneous horizontal translation of two prescribed closed drawings.
The left diagram lies below the right one, so every cut through an event on
one side sees the empty boundary word on the other. -/
theorem exists_sliced_common_placement (d : D.SlicedProjection) (e : E.SlicedProjection)
    {x b : ℝ} (left : ∀ p ∈ G.surface.support, p.1 < x ∧ p.2.2 < b)
    (right : ∀ p ∈ H.surface.support, x+1 ≤ p.1 ∧ b ≤ p.2.2) :
    ∃ (K : ColoredRibbonSurface C [] []) (T : Juxtaposition G H K) (P : StandardProjection K)
      (n : P.SlicedProjection), T.placement.leftShift = T.placement.rightShift ∧
      WordEquiv false n.readWord (d.readWord.tensor e.readWord) := by
  let U := G.surface.support ∪ H.surface.support
  let margin (p : Space) := min p.2.2 (1-p.2.2)
  have interior : ∀ p ∈ U, 0 < margin p := by
    intro p h
    obtain ⟨lo,hi⟩ : p.2.2 ∈ Ioo (0 : ℝ) 1 :=
      h.elim G.surface.height_mem_Ioo_of_closed H.surface.height_mem_Ioo_of_closed
    exact lt_min lo (sub_pos.mpr hi)
  obtain ⟨δ,hδ,small⟩ := (G.surface.isCompact.union H.surface.isCompact).exists_forall_le'
    (f := margin) (continuous_snd.snd.min (continuous_const.sub continuous_snd.snd)).continuousOn interior
  let a (z : ℝ) := -x * profile δ z
  have ha : ContDiff ℝ ∞ a := by dsimp [a,profile]; fun_prop
  have mid {p : Space} (hp : p ∈ U) : a p.2.2 = -x := by
    have le := small p hp
    rw [show a p.2.2 = -x * profile δ p.2.2 from rfl,profile_middle hδ (le.trans (min_le_left ..))
      (by linarith [le.trans (min_le_right p.2.2 (1-p.2.2))]),mul_one]
  have off (z : ℝ) : boundaryOffset 0 0 z = 0 := by simp [boundaryOffset]
  let Q : LateralPlacement G.surface H.surface := {
    leftShift := a, rightShift := a, left_smooth := ha, right_smooth := ha
    collars := ⟨δ/2,by positivity,fun z hz ↦ by simp [a,profile_lower hδ hz.2],
      fun z hz ↦ by simp [a,profile_upper hδ hz.1]⟩
    left_side := fun p hp ↦ by
      change p.1 + a p.2.2 < boundaryOffset 0 0 p.2.2 + 1/2
      rw [mid (.inl hp),off]; linarith [(left _ hp).1]
    right_side := fun p hp ↦ by
      change boundaryOffset 0 0 p.2.2 + 1/2 < p.1 + a p.2.2
      rw [mid (.inr hp),off]; linarith [(right _ hp).1] }
  let P := Q.projection D E (-x) (-x)
    (fun q ↦ CouponFrame.realizes_shear (D.flat q) ha _ (fun z hz ↦ by
      obtain ⟨p,hp,rfl⟩ := coupon_height_mem D q hz
      exact mid (.inl hp)))
    (fun q ↦ CouponFrame.realizes_shear (E.flat q) ha _ (fun z hz ↦ by
      obtain ⟨p,hp,rfl⟩ := coupon_height_mem E q hz
      exact mid (.inr hp)))
  have lo (u : Event G) : u.upper D < b := by
    obtain ⟨p,hp,eq⟩ := (event_extents D u).2
    exact eq ▸ (left p hp).2
  have hi (v : Event H) : b ≤ v.lower E := by
    obtain ⟨p,hp,eq⟩ := (event_extents E v).1
    exact eq ▸ (right p hp).2
  have below (u : Event G) : ∃ U : CutContext H (u.center D) univ, U.colors = [] := by
    refine ⟨CutContext.emptyOfDisjoint (fun p eq ↦ ?_),rfl⟩
    have h := (right _ (H.surface.coreCurve_mem_support p)).2
    change b ≤ (H.surface.location p).2 at h
    exact fun _ ↦ ((u.center_mem_extent D).2.trans_lt (lo u)).not_ge (eq ▸ h)
  have above (v : Event H) : ∃ U : CutContext G (v.center E) univ, U.colors = [] := by
    refine ⟨CutContext.emptyOfDisjoint (fun p eq ↦ ?_),rfl⟩
    have h := (left _ (G.surface.coreCurve_mem_support p)).2
    change (G.surface.location p).2 < b at h
    exact fun _ ↦ (eq ▸ h : v.center E < b).not_ge ((hi v).trans (v.center_mem_extent E).1)
  obtain ⟨n,word⟩ := Q.juxtaposition.exists_tensor_slicing P Q.sameCoreHeights_left Q.sameCoreHeights_right
    d e (fun u _ v _ ↦ (lo u).trans_le (hi v)) (fun u _ ↦ below u) (fun v _ ↦ above v)
  exact ⟨_,Q.juxtaposition,P,n,rfl,word⟩

end Turaev94.KirbyCalculus
