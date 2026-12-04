/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.FennRourkeSignature
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeSeparated
import all Turaev94.KirbyCalculus.MovesProofs.CrossingPaths
import all Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection
import Turaev94.KirbyCalculus.MovesProofs.MixedCrossings
public import Turaev94.KirbyCalculus.MovesProofs.DiagramIsotopySignature

/-!
# Exterior components in the Fenn–Rourke linking matrix

The cylinder is convex. Contract the meridian in it and interpolate each
turned strand to its original position. Both homotopies avoid every exterior
component, even when its projection crosses the picture of the cylinder.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function Real Filter Topology MeasureTheory CrossingPaths PlanarIntersection
open scoped ContDiff

private theorem TwistCylinder.convex_window (U : TwistCylinder) : Convex ℝ U.window := by
  intro p hp q hq a b ha hb hab
  change ‖U.displacement (a • p + b • q)‖ ≤ _ ∧ _ ∈ Icc _ _
  have aff : U.displacement (a • p + b • q) = a • U.displacement p + b • U.displacement q := by
    apply Complex.ext <;> simp [TwistCylinder.displacement]
    · linear_combination U.center.re * hab
    · linear_combination U.center.im * hab
  refine ⟨?_,convex_Icc _ _ hp.2 hq.2 ha hb hab⟩
  rw [aff]
  calc
    _ ≤ ‖a • U.displacement p‖ + ‖b • U.displacement q‖ := norm_add_le ..
    _ ≤ a * (2*U.radius) + b * (2*U.radius) := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
    _ = _ := by rw [← add_mul,hab,one_mul]

private theorem TwistCylinder.meridian_mem_window (U : TwistCylinder) (u : ℝ) : U.meridian u ∈ U.window := by
  refine ⟨?_,Ioo_subset_Icc_self (U.meridian_height u)⟩
  change ‖circleMap U.center U.radius u - U.center‖ ≤ _
  rw [circleMap_sub_center,norm_circleMap_zero,abs_of_pos U.radius_pos]
  linarith [U.radius_pos]

namespace FennRourkeInsertion

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q)

private theorem replaces_curve (i : Fin m) (u : ℝ) :
    h.cylinder.replaces (P.link.curve i u) (Q.link.curve (h.components i.succ) u) := by
  have per : Periodic (fun x ↦ (P.link.curve i x,Q.link.curve (h.components i.succ) x)) (2*π) :=
    fun x ↦ Prod.ext (P.link.periodic_curve i x) (Q.link.periodic_curve _ x)
  obtain ⟨v,hv,e⟩ := per.exists_mem_Ico₀ two_pi_pos u
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  rw [e₁,e₂]
  exact h.link_pieces (i,⟨v,hv⟩)

private theorem fixed_curve {i : Fin m} (hi : Disjoint (range (P.link.curve i)) h.cylinder.window) :
    Q.link.curve (h.components i.succ) = P.link.curve i :=
  funext fun u ↦ (h.replaces_curve i u).2 (disjoint_left.mp hi (mem_range_self u))

/-- A component missing the spatial twist cylinder has zero linking with the
inserted meridian, irrespective of overlaps in the projection plane. -/
theorem meridian_linkingMatrix_eq_zero {i : Fin m}
    (hi : Disjoint (range (P.link.curve i)) h.cylinder.window) :
    Q.link.linkingMatrix (h.components 0) (h.components i.succ) = 0 := by
  let a := Q.link.curve (h.components 0)
  let b := Q.link.curve (h.components i.succ)
  let f (z : ℝ × ℝ) := (1-z.1) • a z.2 + z.1 • a 0
  have sm : ContDiff ℝ ∞ f := ((contDiff_const.sub contDiff_fst).smul
    ((Q.link.contDiff_curve _).comp contDiff_snd)).add (contDiff_fst.smul contDiff_const)
  have inside u : a u ∈ h.cylinder.window := by
    rw [show a u = _ from h.meridian_curve u]
    exact h.cylinder.meridian_mem_window u
  have out v : b v ∉ h.cylinder.window := by
    rw [show b v = _ from congrFun (h.fixed_curve hi) v]
    exact disjoint_left.mp hi (mem_range_self v)
  have hom := eventually_arcIntegral_eq_of_homotopy (f := f) (g := fun z ↦ b z.2)
    sm.continuous ((Q.link.contDiff_curve _).continuous.comp continuous_snd)
    (fun _ ↦ sm.comp (contDiff_const.prodMk contDiff_id)) (fun _ ↦ Q.link.contDiff_curve _)
    (fun t u ↦ by simp only [f,a,Q.link.periodic_curve _ u]) (fun _ ↦ Q.link.periodic_curve _)
    (fun t ht u v e ↦ out v (e ▸ (show f (t,u) ∈ _ from h.cylinder.convex_window
      (inside u) (inside 0) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..))))
  have count := eventually_arcIntegral_eq_linkingMatrix Q.link (h.components.injective.ne (Fin.succ_ne_zero i).symm)
  obtain ⟨r,e,d,hr⟩ := (hom.and (count.and self_mem_nhdsWithin)).exists
  have eq : arcIntegral r a b 0 (2*π) = 0 := by
    simpa [f,arcIntegral,integrand,kernel] using e
  rw [eq] at d
  have nz := (integral_density_pos (show 0 < r from hr)).ne'
  exact_mod_cast neg_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_right nz)

/-- Turning the strands preserves every mixed entry paired with an exterior
component. The other component may traverse the cylinder any number of times. -/
theorem linkingMatrix_eq_of_disjoint_window {i j : Fin m} (ne : i ≠ j)
    (hj : Disjoint (range (P.link.curve j)) h.cylinder.window) :
    Q.link.linkingMatrix (h.components i.succ) (h.components j.succ) = P.link.linkingMatrix i j := by
  let a := P.link.curve i
  let b := P.link.curve j
  let a' := Q.link.curve (h.components i.succ)
  let f (z : ℝ × ℝ) := (1-z.1) • a z.2 + z.1 • a' z.2
  have ne' := h.components.injective.ne (Fin.succ_injective _ |>.ne ne)
  rw [P.link.linkingMatrix_eq_overcrossingSum ne,Q.link.linkingMatrix_eq_overcrossingSum ne']
  symm
  have sm : ContDiff ℝ ∞ f := ((contDiff_const.sub contDiff_fst).smul
    ((P.link.contDiff_curve _).comp contDiff_snd)).add (contDiff_fst.smul ((Q.link.contDiff_curve _).comp contDiff_snd))
  apply FramedLinkDiagram.overcrossingSum_eq_of_homotopy ne ne' f (fun z ↦ b z.2)
    sm.continuous ((P.link.contDiff_curve _).continuous.comp continuous_snd)
    (fun _ ↦ sm.comp (contDiff_const.prodMk contDiff_id)) (fun _ ↦ P.link.contDiff_curve _)
    (fun t u ↦ by simp only [f,a,a',P.link.periodic_curve _ u,Q.link.periodic_curve _ u]) (fun _ ↦ P.link.periodic_curve _)
  · intro t ht u v
    by_cases hu : a u ∈ h.cylinder.window
    · have e : a' u = _ := (h.replaces_curve i u).1 hu
      have hu' : a' u ∈ h.cylinder.window := by
        rw [e]
        exact ⟨(h.cylinder.norm_displacement_rotate _).trans_le hu.1,hu.2⟩
      intro eq
      apply disjoint_left.mp hj (mem_range_self v)
      change b v ∈ h.cylinder.window
      rw [← eq]
      exact h.cylinder.convex_window hu hu' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
    · have e : a' u = a u := (h.replaces_curve i u).2 hu
      have same : f (t,u) = a u := by simp only [f,e,← add_smul,sub_add_cancel,one_smul]
      rw [same]
      exact fun eq ↦ disjoint_left.mp (P.link.pairwise_disjoint_range_curve ne) (mem_range_self _) ⟨_,eq.symm⟩
  · simp [f,a]
  · exact fun _ ↦ rfl
  · simp [f,a']
  · exact fun u ↦ (congrFun (h.fixed_curve hj) u).symm

/-- For an arbitrary link, the signature increases by one whenever all
enclosed surgery strands belong to at most one component. The window may
also contain an arbitrary bundle of colored graph strands. -/
theorem signature_eq_add_one_of_pairwise_exterior
    (exterior : ∀ i j : Fin m, i ≠ j → Disjoint (range (P.link.curve i)) h.cylinder.window ∨
      Disjoint (range (P.link.curve j)) h.cylinder.window) :
    Q.link.signature = P.link.signature + 1 := by
  apply h.signature_eq_add_one_of_mixed
  intro i j ne
  rcases exterior i j ne with hi | hj
  · rw [h.meridian_linkingMatrix_eq_zero hi,zero_mul,add_zero,Q.link.linkingMatrix_symm,P.link.linkingMatrix_symm]
    exact h.linkingMatrix_eq_of_disjoint_window ne.symm hi
  · rw [h.meridian_linkingMatrix_eq_zero hj,mul_zero,add_zero]
    exact h.linkingMatrix_eq_of_disjoint_window ne hj

end FennRourkeInsertion
end Turaev94.KirbyCalculus
