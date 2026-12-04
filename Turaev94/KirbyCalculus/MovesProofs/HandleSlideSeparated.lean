/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideSignature
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods

/-!
# The signature of a slide with a separated band-sum projection

If the stationary core and every other untouched core miss the projected
pants, and the projected parallel annulus misses the other components, the
boundary geometry forces the mixed terms of the slide formula.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.HandleSlide

open CategoryTheory RibbonGraphs Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m} (h : HandleSlide P Q)

private theorem mem_pants_iff (p : ℂ) : p ∈ pantsDomain ↔
    dist p 0 ≤ 3 ∧ 1/4 ≤ dist p (-1) ∧ 1/4 ≤ dist p 1 := by
  simp only [pantsDomain,mem_ofPred_eq,dist_eq_norm,sub_zero,sub_neg_eq_add]

private theorem inner_mem_pants (t : ℝ) : circleMap (-1) (1/4) t ∈ pantsDomain := by
  let p := circleMap (-1) (1/4) t
  have d : dist p (-1) = 1/4 := Metric.mem_sphere.mp (circleMap_mem_sphere _ (by norm_num) _)
  have a := dist_triangle p (-1) 0
  have b := dist_triangle (-1) p 1
  rw [dist_comm (-1) p] at b
  norm_num [d,dist_eq_norm] at a b
  rw [mem_pants_iff]
  change dist p 0 ≤ 3 ∧ 1/4 ≤ dist p (-1) ∧ 1/4 ≤ dist p 1
  refine ⟨?_,d.ge,?_⟩
  all_goals
    simp only [dist_eq_norm,sub_zero,sub_neg_eq_add] at d ⊢
    linarith

private theorem outer_mem_pants (t : ℝ) : circleMap 0 3 t ∈ pantsDomain := by
  let p := circleMap 0 3 t
  have d : dist p 0 = 3 := Metric.mem_sphere.mp (circleMap_mem_sphere _ (by norm_num) _)
  have a := dist_triangle p (-1) 0
  have b := dist_triangle p 1 0
  rw [d] at a b
  norm_num at a b
  rw [mem_pants_iff]
  change dist p 0 ≤ 3 ∧ _
  exact ⟨d.le,by constructor <;> linarith⟩

/-- For this projected separation of the actual pants and annulus, the
whole surgery signature is unchanged, in either band-sum orientation. -/
theorem signature_eq_of_separated_projection
    (pants : ∀ k, k ≠ h.moving → Disjoint
      ((fun p : Space ↦ (⟨p.1,p.2.2⟩ : ℂ)) '' (h.pants.chart '' pantsDomain))
      (range (P.link.plane k)))
    (annulus : ∀ k, k ≠ h.moving → k ≠ h.stationary → Disjoint
      ((fun p : Space ↦ (⟨p.1,p.2.2⟩ : ℂ)) '' h.annulus.support) (range (P.link.plane k))) :
    P.link.signature = Q.link.signature := by
  let pic (p : Space) : ℂ := ⟨p.1,p.2.2⟩
  have old : range (P.link.plane h.moving) ⊆ pic '' (h.pants.chart '' pantsDomain) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨_,inner_mem_pants t,rfl⟩,congrArg pic (h.bottom_moving t)⟩
  have new : range (Q.link.plane (h.components h.moving)) ⊆ pic '' (h.pants.chart '' pantsDomain) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨_,outer_mem_pants t,rfl⟩,congrArg pic (h.top t)⟩
  have orig : h.parallel.plane 0 = P.link.plane h.stationary := funext fun t ↦ congrArg pic (h.original t)
  have parallel : range (h.parallel.plane 1) ⊆ pic '' (h.pants.chart '' pantsDomain) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,((h.pants_annulus.symm ▸ (mem_range_self t : h.parallel.curve 1 t ∈ range (h.parallel.curve 1))).1),rfl⟩
  have fr : P.link.framing h.stationary = 0 := by
    rw [← h.longitude]
    apply h.parallel.linkingMatrix_eq_zero_of_disjoint_plane (by decide)
    rw [orig]
    exact ((pants _ h.different.symm).mono_left parallel).symm
  have stationary : range (P.link.plane h.stationary) ⊆ pic '' h.annulus.support := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,hu,eq⟩ := (h.parallel.periodic_curve 0).exists_mem_Ico₀ Real.two_pi_pos t
    have hu' : u/(2*Real.pi) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hu.1 Real.two_pi_pos.le,(div_le_one Real.two_pi_pos).mpr hu.2.le⟩
    have e := h.inner _ hu'
    rw [show 2*Real.pi*(u/(2*Real.pi)) = u by field_simp] at e
    exact ⟨_,⟨(_,0),⟨hu',by constructor <;> norm_num⟩,rfl⟩,
      congrArg pic (e.trans (eq.symm.trans (h.original t)))⟩
  apply h.signature_eq_of_mixed
  intro k hk
  have oldZero := P.link.linkingMatrix_eq_zero_of_disjoint_plane hk.symm ((pants k hk).mono_left old)
  have changed : Q.link.plane (h.components k) = P.link.plane k := funext fun t ↦ congrArg pic (h.curves_eq k hk t)
  have newZero := Q.link.linkingMatrix_eq_zero_of_disjoint_plane (h.components.injective.ne hk.symm)
    (changed ▸ (pants k hk).mono_left new)
  have otherZero : P.link.linkingMatrix h.stationary k = 0 := by
    by_cases e : k = h.stationary
    · subst k
      simpa using fr
    · exact P.link.linkingMatrix_eq_zero_of_disjoint_plane (Ne.symm e) ((annulus k hk e).mono_left stationary)
  simp only [newZero,oldZero,otherZero,mul_zero,add_zero]

end Turaev94.KirbyCalculus.HandleSlide
