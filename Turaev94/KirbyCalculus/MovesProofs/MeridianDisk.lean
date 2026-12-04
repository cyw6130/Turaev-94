/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Turaev94.KirbyCalculus.MovesProofs.LocalizedMotion
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods

/-!
# Moving a separated round core onto the tilted meridian

The pointwise straight-line homotopy from the round core to the meridian
comes from a path of affine diffeomorphisms. If the projected ellipse lies
in the separated disk, convexity keeps the entire track away from the old
link and graph. Localization then fixes both old pieces pointwise.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Real Set Metric
open scoped ContDiff

noncomputable section

namespace TwistCylinder

private def roundCore (c : ℂ) (r t : ℝ) : Space :=
  ((circleMap c r t).re,0,(circleMap c r t).im)

private theorem exists_affine_meridian_motion (U : TwistCylinder) (c : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ I : SpaceIsotopy, ∀ t s, I.forward (t,roundCore c r s) =
      (1-smoothTransition t) • roundCore c r s + smoothTransition t • U.meridian s := by
  let X := U.center.re
  let Y := U.center.im
  let Z := (U.bottom+U.top)/2
  let k := U.radius/r
  let l := (U.top-U.bottom)/4/r
  have hk : 0 < k := div_pos U.radius_pos hr
  have hl : 0 < l := div_pos (div_pos (sub_pos.mpr U.height_pos) (by norm_num)) hr
  let scale (k t : ℝ) := 1-smoothTransition t + smoothTransition t*k
  have pos {k : ℝ} (h : 0 < k) (t : ℝ) : 0 < scale k t := by
    by_cases ht : smoothTransition t = 0
    · simp [scale,ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (smoothTransition.le_one t))
        (mul_pos (lt_of_le_of_ne (smoothTransition.nonneg t) (Ne.symm ht)) h)
  let shift (x y t : ℝ) := x + smoothTransition t*(y-x)
  let cz (t z : ℝ) := c.im + (z - shift c.im Z t)/scale l t
  let I : SpaceIsotopy := {
    forward := fun ⟨t,x,y,z⟩ ↦ (shift c.re X t+scale k t*(x-c.re),
      y+smoothTransition t*(Y+k*(z-c.im)),shift c.im Z t+scale l t*(z-c.im))
    backward := fun ⟨t,x,y,z⟩ ↦ (c.re + (x-shift c.re X t)/scale k t,
      y-smoothTransition t*(Y+k*(cz t z-c.im)),cz t z)
    smooth := by dsimp [scale,shift]; fun_prop
    smooth_inv := by
      have nk (t : ℝ) := (pos hk t).ne'
      have nl (t : ℝ) := (pos hl t).ne'
      have sm (a : ℝ) : ContDiff ℝ ∞ (scale a) := by dsimp [scale]; fun_prop
      have sk : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ scale k p.1) := (sm k).comp contDiff_fst
      have sl : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ scale l p.1) := (sm l).comp contDiff_fst
      dsimp [cz,shift]
      fun_prop (disch := intro p; first | exact nk _ | exact nl _)
    left_inv := by
      rintro t _ ⟨x,y,z⟩
      dsimp [cz]
      ext <;> dsimp <;> field_simp [(pos hk t).ne',(pos hl t).ne'] <;> ring
    right_inv := by
      rintro t _ ⟨x,y,z⟩
      dsimp [cz]
      ext <;> dsimp <;> field_simp [(pos hk t).ne',(pos hl t).ne'] <;> ring
    start := by rintro ⟨x,y,z⟩; simp [scale,shift] }
  refine ⟨I,fun t s ↦ ?_⟩
  have trig (a : ℂ) (b : ℝ) : circleMap a b s = a + circleMap 0 b s := by simp [circleMap]
  simp only [I,roundCore,meridian,trig c r,trig U.center U.radius,Complex.add_re,Complex.add_im,
    circleMap_zero_re,circleMap_zero_im,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,
    scale,shift,k,l,X,Y,Z]
  ext <;> dsimp <;> field_simp [hr.ne'] <;> ring

end TwistCylinder

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m : ℕ} {P : SurgeryPair C m}

/-- A round separated component can be placed on the actual tilted meridian,
simultaneously fixing all original core curves and graph patches. -/
theorem SurgeryPair.SeparatedDisk.exists_isotopy_to_meridian (disk : P.SeparatedDisk) (U : TwistCylinder)
    (inside : ∀ s, dist (⟨(U.meridian s).1,(U.meridian s).2.2⟩ : ℂ) disk.center ≤ disk.radius) :
    ∃ J : SpaceIsotopy,
      (∀ t p, p ∈ range P.link.lifted ∪ P.graph.surface.support → J.forward (t,p) = p) ∧
      ∀ s, J.forward (1,(P.insertKirbyCircle disk .positive).link.curve 0 s) = U.meridian s := by
  obtain ⟨I,move⟩ := U.exists_affine_meridian_motion disk.center disk.radius disk.positive
  let c := TwistCylinder.roundCore disk.center disk.radius
  let R := P.insertKirbyCircle disk .positive
  have curve (s : ℝ) : R.link.curve 0 s = c s := by
    change (_, -(0 : ℝ),_) = _
    rw [neg_zero]
    rfl
  let pic (p : Space) : ℂ := ⟨p.1,p.2.2⟩
  let K := range (R.link.curve 0)
  let O := range P.link.lifted ∪ P.graph.surface.support
  have co : IsClosed O := by
    have eq : range P.link.lifted = ⋃ i, range (P.link.curve i) := by
      exact Subset.antisymm (by rintro p ⟨⟨i,t⟩,rfl⟩; exact mem_iUnion.mpr ⟨i,t.val,rfl⟩)
        (iUnion_subset P.link.range_curve_subset_range_lifted)
    exact (eq ▸ (isCompact_iUnion P.link.isCompact_range_curve).isClosed : IsClosed (range P.link.lifted)).union
      P.graph.surface.isCompact.isClosed
  have apart : Disjoint (I.forward '' (Icc 0 1 ×ˢ K)) O := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨t,p⟩,⟨_,⟨s,rfl⟩⟩,rfl⟩ hp
    have ball : pic (I.forward (t,R.link.curve 0 s)) ∈ closedBall disk.center disk.radius := by
      rw [curve,show c s = TwistCylinder.roundCore disk.center disk.radius s from rfl,move]
      have lin (a b : ℝ) (p q : Space) : pic (a • p+b • q) = a • pic p+b • pic q := by
        apply Complex.ext <;> simp [pic,Complex.real_smul]
      rw [lin]
      apply (convex_closedBall disk.center disk.radius) _ _ (sub_nonneg.mpr (smoothTransition.le_one t))
        (smoothTransition.nonneg t) (sub_add_cancel _ _)
      · exact (circleMap_mem_sphere disk.center disk.positive.le s).le
      · exact inside s
    have out : disk.radius < dist (pic (I.forward (t,R.link.curve 0 s))) disk.center := by
      rcases hp with ⟨a,ea⟩ | hg
      · rw [← ea]
        exact disk.outside_link a
      · exact disk.outside_graph _ hg
    exact out.not_ge ball
  obtain ⟨J,B,_,disj,eq,fix⟩ := I.exists_compactly_supported_endpoint_avoiding
    (R.link.isCompact_range_curve 0) co apart
  refine ⟨J,fun t p hp ↦ fix t p (fun hb ↦ disjoint_left.mp disj hb hp),fun s ↦ ?_⟩
  change J.forward (1,R.link.curve 0 s) = _
  rw [eq _ ⟨s,rfl⟩,curve,show c s = TwistCylinder.roundCore disk.center disk.radius s from rfl,move]
  simp

end
end Turaev94.KirbyCalculus
