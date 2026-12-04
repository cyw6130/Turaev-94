/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Straightening the rotation profile inside the Fenn–Rourke cylinder

A radial cutoff separates the full strand bundle from its surrounding meridian.
It gives a smooth ambient isotopy replacing the prescribed angular profile on
the bundle by any other smooth profile with the same endpoint collars, while
fixing the meridian and the exterior pointwise.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set
open scoped ContDiff

noncomputable section

namespace TwistCylinder

/-- Rotate a horizontal slice by a specified angle about the cylinder axis. -/
def rotateBy (U : TwistCylinder) (a : ℝ) (p : Space) : Space :=
  let z := U.center + circleMap 0 1 a * U.displacement p
  (z.re,z.im,p.2.2)

private theorem displacement_rotateBy (U : TwistCylinder) (a : ℝ) (p : Space) :
    U.displacement (U.rotateBy a p) = circleMap 0 1 a * U.displacement p := add_sub_cancel_left ..

private theorem norm_displacement_rotateBy (U : TwistCylinder) (a : ℝ) (p : Space) :
    ‖U.displacement (U.rotateBy a p)‖ = ‖U.displacement p‖ := by
  rw [displacement_rotateBy,norm_mul,norm_circleMap_zero,abs_one,one_mul]

private theorem rotateBy_zero (U : TwistCylinder) (p : Space) : U.rotateBy 0 p = p := by
  unfold rotateBy displacement
  simp [circleMap]

private theorem rotateBy_add (U : TwistCylinder) (a b : ℝ) (p : Space) :
    U.rotateBy a (U.rotateBy b p) = U.rotateBy (a+b) p := by
  have e : circleMap 0 1 a * circleMap 0 1 b = circleMap 0 1 (a+b) := by
    simpa using circleMap_zero_mul 1 1 a b
  have xy : U.center + circleMap 0 1 a * U.displacement (U.rotateBy b p) =
      U.center + circleMap 0 1 (a+b) * U.displacement p := by
    rw [displacement_rotateBy,← mul_assoc,e]
  exact Prod.ext (congrArg Complex.re xy) (Prod.ext (congrArg Complex.im xy) rfl)

private theorem smooth_displacement (U : TwistCylinder) : ContDiff ℝ ∞ U.displacement := by
  unfold displacement
  simp only [Complex.mk_eq_add_mul_I]
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)).sub contDiff_const

private theorem smooth_rotateBy (U : TwistCylinder) :
    ContDiff ℝ ∞ (fun p : ℝ × Space ↦ U.rotateBy p.1 p.2) := by
  unfold rotateBy
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,circleMap_zero_re,circleMap_zero_im]
  simp only [displacement,Complex.sub_re,Complex.sub_im,one_mul]
  fun_prop

private theorem isClosed_window (U : TwistCylinder) : IsClosed U.window := by
  exact (isClosed_le U.smooth_displacement.continuous.norm continuous_const).inter
    (isClosed_Icc.preimage continuous_snd.snd)

end TwistCylinder

namespace FennRourkeInsertion

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q)

private theorem exists_inner_radius :
    ∃ r : ℝ, 0 ≤ r ∧ r < h.cylinder.radius ∧
      ∀ p ∈ (range P.link.lifted ∪ P.graph.surface.support) ∩ h.cylinder.window,
        ‖h.cylinder.displacement p‖ ≤ r := by
  let K := (range P.link.lifted ∪ P.graph.surface.support) ∩ h.cylinder.window
  have hr : range P.link.lifted = ⋃ i, range (P.link.curve i) := by
    apply Subset.antisymm
    · rintro p ⟨⟨i,t⟩,rfl⟩
      exact mem_iUnion.mpr ⟨i,t.val,rfl⟩
    · exact iUnion_subset P.link.range_curve_subset_range_lifted
  have hc : IsCompact K := by
    dsimp only [K]
    rw [hr]
    exact ((isCompact_iUnion P.link.isCompact_range_curve).union P.graph.surface.isCompact).inter_right
      h.cylinder.isClosed_window
  have inside : ∀ p ∈ K, ‖h.cylinder.displacement p‖ < h.cylinder.radius := by
    rintro p ⟨hp,hw⟩
    rw [TwistCylinder.displacement,← dist_eq_norm]
    rcases hp with hl | hg
    · obtain ⟨i,hi⟩ := (h.strands.link_section p hw).mp hl
      rw [hi]
      exact h.strands.link_inside i
    · obtain ⟨j,hj⟩ := (h.strands.graph_section p hw).mp hg
      exact h.strands.graph_inside j _ hj
  by_cases ne : K.Nonempty
  · obtain ⟨p,hp,largest⟩ := hc.exists_isMaxOn ne h.cylinder.smooth_displacement.continuous.norm.continuousOn
    exact ⟨_,norm_nonneg _,inside p hp,fun _ hq ↦ largest hq⟩
  · exact ⟨0,le_rfl,h.cylinder.radius_pos,fun p hp ↦ (ne ⟨p,hp⟩).elim⟩

/-- Change the twist profile on every old link and graph point in the cylinder
by a smooth isotopy supported away from the meridian and the exterior. -/
theorem exists_isotopy_changing_profile (θ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ θ)
    (ends : ∀ z, z ∉ Ioo h.cylinder.bottom h.cylinder.top → θ z = h.cylinder.angle z) :
    ∃ J : SpaceIsotopy,
      (∀ t p, p ∉ h.cylinder.window → J.forward (t,p) = p) ∧
      (∀ t s, J.forward (t,h.cylinder.meridian s) = h.cylinder.meridian s) ∧
      ∀ p ∈ (range P.link.lifted ∪ P.graph.surface.support) ∩ h.cylinder.window,
        J.forward (1,h.cylinder.rotate p) = h.cylinder.rotateBy (θ p.2.2) p := by
  obtain ⟨r,hr,lt,core⟩ := h.exists_inner_radius
  let U := h.cylinder
  let d := U.radius^2-r^2
  have hd : 0 < d := by dsimp [d,U]; nlinarith [sq_lt_sq' (by linarith : -h.cylinder.radius < r) lt]
  let w (p : Space) := Real.smoothTransition ((U.radius^2 - ‖U.displacement p‖^2)/d)
  have hw : ContDiff ℝ ∞ w := by
    simp only [w,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    apply Real.smoothTransition.contDiff.comp
    simp only [TwistCylinder.displacement,Complex.sub_re,Complex.sub_im]
    fun_prop
  let a (p : Space) := w p * (θ p.2.2 - U.angle p.2.2)
  have ha : ContDiff ℝ ∞ a := hw.mul ((smooth.comp contDiff_snd.snd).sub (U.smooth.comp contDiff_snd.snd))
  have ar (t : ℝ) (p : Space) : a (U.rotateBy t p) = a p := by
    simp only [a,w,TwistCylinder.norm_displacement_rotateBy]
    rfl
  let J : SpaceIsotopy := {
    forward := fun q ↦ U.rotateBy (q.1 * a q.2) q.2
    backward := fun q ↦ U.rotateBy (-(q.1 * a q.2)) q.2
    smooth := U.smooth_rotateBy.comp ((contDiff_fst.mul (ha.comp contDiff_snd)).prodMk contDiff_snd)
    smooth_inv := U.smooth_rotateBy.comp ((contDiff_fst.mul (ha.comp contDiff_snd)).neg.prodMk contDiff_snd)
    left_inv := fun t _ p ↦ by rw [ar,TwistCylinder.rotateBy_add,neg_add_cancel,TwistCylinder.rotateBy_zero]
    right_inv := fun t _ p ↦ by rw [ar,TwistCylinder.rotateBy_add,add_neg_cancel,TwistCylinder.rotateBy_zero]
    start := fun p ↦ by rw [zero_mul,TwistCylinder.rotateBy_zero] }
  have zero (p : Space) (hp : U.radius ≤ ‖U.displacement p‖) : w p = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ U.radius_pos.le hp 2)) hd.le)
  refine ⟨J,?_,?_,?_⟩
  · intro t p hp
    have az : a p = 0 := by
      by_cases hz : p.2.2 ∈ Ioo U.bottom U.top
      · have radial : U.radius ≤ ‖U.displacement p‖ := by
          by_contra! e
          exact hp ⟨e.le.trans (by linarith [U.radius_pos]),Ioo_subset_Icc_self hz⟩
        simp [a,zero p radial]
      · simp [a,ends _ hz,U]
    change U.rotateBy (t * a p) p = p
    rw [az,mul_zero,TwistCylinder.rotateBy_zero]
  · intro t s
    have radial : ‖U.displacement (U.meridian s)‖ = U.radius := by
      change ‖circleMap U.center U.radius s - U.center‖ = U.radius
      rw [circleMap_sub_center,norm_circleMap_zero,abs_of_pos U.radius_pos]
    change U.rotateBy (t * a (U.meridian s)) _ = _
    simp [a,zero _ radial.ge,TwistCylinder.rotateBy_zero]
  · intro p hp
    have small := core p hp
    have one : w p = 1 := Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr
      (by dsimp only [d]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) small 2]))
    change U.rotateBy (1 * a (U.rotateBy (U.angle p.2.2) p)) (U.rotateBy (U.angle p.2.2) p) = _
    rw [one_mul,ar,TwistCylinder.rotateBy_add]
    simp [a,one,U]

end FennRourkeInsertion
end
end Turaev94.KirbyCalculus
