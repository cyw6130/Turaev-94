/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponBall
public import Turaev94.RibbonGraphs.Projection
import Mathlib.Tactic.Linarith

/-!
# Simultaneous flattening of rigid coupons in disjoint moving balls

Apply a local rotation about each coupon center. Its support stays in the
outer ball and its action on the inner ball preserves distance to the center.
Thus the other corrections fix the whole corrected coupon. Composing the
corrections with the original motion preserves its endpoint matching,
including its action on oriented supports and all attachment intervals.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open CategoryTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

private theorem compose_on_balls {ι : Type*} [DecidableEq ι]
    (c : ι → ℝ → FrameSpace) (r : ι → ℝ) (positive : ∀ i, 0 < r i)
    (apart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → r i + r j ≤ dist (c i t) (c j t))
    (J : ι → AmbientIsotopy) (B : ι → ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace)
    (ends : ∀ i p, (J i).endpoint p = p)
    (inner : ∀ i t p, ‖coordinates p - c i t‖ ≤ r i / 2 →
      coordinates ((J i).forward (t,p)) = c i t + B i t (coordinates p - c i t))
    (outer : ∀ i t p, r i ≤ ‖coordinates p - c i t‖ → (J i).forward (t,p) = p)
    (S : Finset ι) :
    ∃ K : AmbientIsotopy, (∀ p, K.endpoint p = p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i ∈ S, ∀ p, ‖coordinates p - c i t‖ ≤ r i / 2 →
        coordinates (K.forward (t,p)) = c i t + B i t (coordinates p - c i t)) ∧
      ∀ t p, (∀ i ∈ S, r i ≤ ‖coordinates p - c i t‖) → K.forward (t,p) = p := by
  have far {t : ℝ} (ht : t ∈ Icc 0 1) {i j : ι} (hij : i ≠ j) {v : FrameSpace}
      (h : ‖v - c i t‖ ≤ r i / 2) : r j ≤ ‖v - c j t‖ := by
    have bound := dist_triangle (c i t) v (c j t)
    rw [dist_comm (c i t) v, dist_eq_norm v (c i t), dist_eq_norm v (c j t)] at bound
    linarith only [apart t ht i j hij, bound, positive i, h]
  induction S using Finset.induction_on with
  | empty => exact ⟨.refl, fun _ ↦ rfl, by simp, fun _ _ _ ↦ rfl⟩
  | insert i S hi ih =>
    obtain ⟨K, endsK, innerK, outerK⟩ := ih
    refine ⟨K.trans (J i), fun p ↦ (ends i (K.endpoint p)).trans (endsK p), ?_, ?_⟩
    · intro t ht j hj p hp
      change coordinates ((J i).forward (t, K.forward (t,p))) = _
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [outerK t p (fun k hk ↦ far ht (i := j) (j := k) (fun eq ↦ hi (eq.symm ▸ hk)) hp)]
        exact inner _ _ _ hp
      · have action := innerK t ht j hj p hp
        have radius : ‖coordinates (K.forward (t,p)) - c j t‖ ≤ r j / 2 := by
          rw [action, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
          exact hp
        rw [outer i t _ (far ht (i := j) (j := i) (fun eq ↦ hi (eq ▸ hj)) radius)]
        exact action
    · intro t p away
      change (J i).forward (t, K.forward (t,p)) = p
      rw [outerK t p (fun j hj ↦ away j (Finset.mem_insert_of_mem hj))]
      exact outer i t p (away i (Finset.mem_insert_self ..))

private theorem depth_of_fixing_normal (A : FrameSpace ≃ₗᵢ[ℝ] FrameSpace) (h : A (coordinateAxis 1) = (coordinateAxis 1)) (v : FrameSpace) :
    A v 1 = v 1 := by
  have e := A.inner_map_map (coordinateAxis 1) v
  rw [h] at e
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using e

/-- Matching depends only on the endpoint diffeomorphism and its spatial differential. -/
theorem _root_.Turaev94.RibbonGraphs.ColoredMatching.nonempty_of_endpoint_eq {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
    {I J : AmbientIsotopy} (m : ColoredMatching I G H) (h : J.endpoint = I.endpoint) :
    Nonempty (ColoredMatching J G H) := by
  have dh : J.tangentEndpoint = I.tangentEndpoint := by unfold AmbientIsotopy.tangentEndpoint; rw [h]
  exact ⟨{ m with
    band_surface := fun b ↦ dh ▸ m.band_surface b
    band_bases := fun b ↦ h ▸ m.band_bases b
    annulus_surface := fun a ↦ dh ▸ m.annulus_surface a
    annulus_direction := fun a ↦ h ▸ m.annulus_direction a
    coupon_surface := fun q ↦ dh ▸ m.coupon_surface q
    coupon_bases := fun q e ↦ h ▸ m.coupon_bases q e
    coupon_attachments := fun q e ↦ h ▸ m.coupon_attachments q e }⟩

/-- Given rigid coupon motions in disjoint interior balls, a single slab isotopy
with the original endpoint and matching keeps every coupon parallel to the picture
plane. This is the rigid, localized stage of I.4.9. -/
theorem exists_isotopy_parallel_of_rigid_coupon_motion
    {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s u : List (SignedColor C)} {G H : ColoredRibbonSurface C s u}
    (D : StandardProjection G) (I : AmbientIsotopy) (m : ColoredMatching I G H)
    (c : Fin G.surface.coupons → ℝ → FrameSpace) (R : Fin G.surface.coupons → ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace)
    (smooth_c : ∀ i, ContDiff ℝ ∞ (c i)) (smooth_R : ∀ i v, ContDiff ℝ ∞ (fun t ↦ R i t v))
    (start : ∀ i, R i 0 = 1) (finish : ∀ i, R i 1 (coordinateAxis 1) = (coordinateAxis 1))
    (r : Fin G.surface.coupons → ℝ) (positive : ∀ i, 0 < r i)
    (inside : ∀ i t, t ∈ Icc (0 : ℝ) 1 → c i t 2 ∈ Icc (r i) (1-r i))
    (apart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → r i + r j ≤ dist (c i t) (c j t))
    (depth : ∀ i, c i 0 1 = (D.frame i).depth)
    (small : ∀ i p, p ∈ (G.surface.coupon i).support → ‖coordinates p - c i 0‖ ≤ r i / 2)
    (rigid : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ∀ p ∈ (G.surface.coupon i).support,
      coordinates (I.forward (t,p)) = c i t + R i t (coordinates p - c i 0)) :
    ∃ J : AmbientIsotopy, J.endpoint = I.endpoint ∧ Nonempty (ColoredMatching J G H) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → ∀ p ∈ (G.surface.coupon i).support, (J.forward (t,p)).2.1 = c i t 1 := by
  have align i := exists_ambient_normal_alignment (c i) (fun t ↦ R i t (coordinateAxis 1)) (smooth_c i)
    (smooth_R i (coordinateAxis 1)) (fun t ↦ (R i t).norm_map (coordinateAxis 1) |>.trans (by simp))
    (by rw [start i, finish i]; rfl) (positive i) (inside i)
  choose A B ends normal inner outer using align
  obtain ⟨K, endsK, innerK, _⟩ := compose_on_balls c r positive apart A B ends inner outer Finset.univ
  have he : (I.trans K).endpoint = I.endpoint := funext (fun p ↦ endsK (I.endpoint p))
  refine ⟨I.trans K, he, m.nonempty_of_endpoint_eq he, ?_⟩
  intro i t ht p hp
  have move := rigid i t ht p hp
  have radius : ‖coordinates (I.forward (t,p)) - c i t‖ ≤ r i / 2 := by
    rw [move, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    exact small i p hp
  have corrected := innerK t ht i (Finset.mem_univ _) _ radius
  rw [move, add_sub_cancel_left] at corrected
  have fixedNormal : ((R i t).trans (B i t)) (coordinateAxis 1) = (coordinateAxis 1) := by
    change B i t (R i t (coordinateAxis 1)) = (coordinateAxis 1)
    simpa only [start i, LinearIsometryEquiv.coe_one, id_eq] using (normal i t).1
  have z := depth_of_fixing_normal _ fixedNormal (coordinates p - c i 0)
  have hp' := hp
  rw [(D.flat i).1] at hp'
  change (coordinates (K.forward (t,I.forward (t,p)))) 1 = _
  rw [corrected]
  change c i t 1 + ((R i t).trans (B i t)) (coordinates p - c i 0) 1 = _
  rw [z]
  change c i t 1 + (p.2.1 - c i 0 1) = _
  rw [depth i, hp'.2, sub_self, add_zero]

end

end Turaev94.RibbonGraphs.CouponFrame
