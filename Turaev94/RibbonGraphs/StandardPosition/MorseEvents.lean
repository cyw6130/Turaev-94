/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CriticalLocus
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Finiteness and signs of Morse height events

Simple zeros of the height derivative are isolated on the closed parameter
interval. Periodicity includes the annular seam. The second derivative test
and the impossibility of a locally constant nondegenerate critical point give
the signed event predicates used in horizontal slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory StandardProjection
open scoped ContDiff Topology

private theorem finite_simple_zeros_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (simple : ∀ u ∈ Icc (0 : ℝ) 1, f u = 0 → deriv f u ≠ 0) :
    {u | u ∈ Icc (0 : ℝ) 1 ∧ f u = 0}.Finite := by
  let S := {u | u ∈ Icc (0 : ℝ) 1 ∧ f u = 0}
  have compact : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hf.continuous continuous_const)
  apply compact.finite
  rw [isDiscrete_iff_nhdsNE]
  intro u hu
  by_contra acc
  have ud := (show AccPt u (𝓟 S) from ⟨acc⟩).uniqueDiffWithinAt
  have eq : EqOn f (fun _ ↦ 0) S := fun _ h ↦ h.2
  exact simple u hu.1 hu.2 (((hf.differentiable (by decide) u).hasDerivAt.hasDerivWithinAt.derivWithin ud).symm.trans
    (((hasDerivWithinAt_const u S (0 : ℝ)).congr eq hu.2).derivWithin ud))

private theorem periodic_derivative {f : ℝ → ℝ} (h : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := fun u ↦
  (deriv_comp_add_const f 1 u).symm.trans (congrArg (fun g ↦ deriv g u) (funext h))

/-- Nondegeneracy of the height critical points on every strand makes their union finite. -/
theorem RibbonSurface.finite_critical_of_nondegenerate {k l : ℕ} (G : RibbonSurface k l)
    (simple : ∀ p : G.CorePoint, (G.tangent p).2 = 0 →
      deriv (deriv (G.heightFunction p.1)) p.2.val ≠ 0) :
    {p : G.CorePoint | (G.tangent p).2 = 0}.Finite := by
  let S (r : G.Strand) := {u | u ∈ Icc (0 : ℝ) 1 ∧ deriv (G.heightFunction r) u = 0}
  have nondeg (p : G.CorePoint) (h : deriv (G.heightFunction p.1) p.2.val = 0) :=
    simple p ((G.deriv_heightFunction p).symm.trans h)
  have small (r) : (S r).Finite := by
    apply finite_simple_zeros_Icc (contDiff_infty_iff_deriv.mp (G.contDiff_projectedCore r).snd).2
    intro u hu hz
    cases r with
    | inl b => exact nondeg ⟨.inl b,u,hu⟩ hz
    | inr a =>
      rcases hu.2.lt_or_eq with h | rfl
      · exact nondeg ⟨.inr a,u,hu.1,h⟩ hz
      · have per : Function.Periodic (G.heightFunction (.inr a)) 1 := fun w ↦
          congrArg (fun x : Space ↦ x.2.2) ((G.annulus a).periodic (1/2) (by norm_num) w)
        have d := periodic_derivative per
        have h₁ := d 0
        have h₂ := periodic_derivative d 0
        rw [zero_add] at h₁ h₂
        change deriv (deriv (G.heightFunction (.inr a))) 1 ≠ 0
        rw [h₂]
        exact nondeg ⟨.inr a,0,le_rfl,zero_lt_one⟩ (h₁.symm.trans hz)
  have (r : G.Strand) : Finite (S r) := (small r).to_subtype
  let code (p : {p : G.CorePoint // (G.tangent p).2 = 0}) : (r : G.Strand) × S r :=
    ⟨p.val.1,p.val.2.val,G.coreParam_mem_Icc p.val,(G.deriv_heightFunction p.val).trans p.property⟩
  apply Finite.of_injective code
  rintro ⟨⟨r,u,hu⟩,h⟩ ⟨⟨s,v,hv⟩,h'⟩ eq
  change Sigma.mk (β := fun r ↦ ↥(S r)) r ⟨u,_⟩ = Sigma.mk s ⟨v,_⟩ at eq
  cases eq
  rfl

private theorem second_deriv_eq_zero_of_min_max {f : ℝ → ℝ} {u : ℝ}
    (mn : IsLocalMin f u) (mx : IsLocalMax f u) : deriv (deriv f) u = 0 := by
  have eq : f =ᶠ[𝓝 u] fun _ ↦ f u := by
    filter_upwards [mn,mx] with v lo hi
    exact le_antisymm hi lo
  have dc : deriv (fun _ : ℝ ↦ f u) = fun _ ↦ 0 := funext fun _ ↦ deriv_const ..
  rw [eq.deriv.deriv_eq,dc,deriv_const]

/-- A Morse height on a surface with regular ends gives the precise minimum
and maximum events, with signed second derivatives. -/
theorem ColoredRibbonSurface.morse_events_of_nondegenerate {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] {s t : List (SignedColor C)}
    (G : ColoredRibbonSurface C s t)
    (interior : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 → G.surface.InteriorParameter p)
    (simple : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
      deriv (deriv (G.surface.heightFunction p.1)) p.2.val ≠ 0) :
    (∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
      (Event.minimum p).Occurs ∨ (Event.maximum p).Occurs) ∧
    (∀ p : G.surface.CorePoint, (Event.minimum p).Occurs →
      0 < deriv (deriv (G.surface.heightFunction p.1)) p.2.val) ∧
    (∀ p : G.surface.CorePoint, (Event.maximum p).Occurs →
      deriv (deriv (G.surface.heightFunction p.1)) p.2.val < 0) := by
  have cont (p : G.surface.CorePoint) : ContinuousAt (G.surface.heightFunction p.1) p.2.val :=
    (G.surface.contDiff_projectedCore p.1).snd.continuous.continuousAt
  refine ⟨fun p h ↦ ?_,fun p h ↦ ?_,fun p h ↦ ?_⟩
  · have dz := (G.surface.deriv_heightFunction p).trans h
    rcases lt_or_gt_of_ne (simple p h) with hn | hp
    · exact Or.inr ⟨interior p h,isLocalMax_of_deriv_deriv_neg hn dz (cont p)⟩
    · exact Or.inl ⟨interior p h,isLocalMin_of_deriv_deriv_pos hp dz (cont p)⟩
  · have dz := h.2.deriv_eq_zero
    rcases lt_or_gt_of_ne (simple p ((G.surface.deriv_heightFunction p).symm.trans dz)) with hn | hp
    · exact (hn.ne (second_deriv_eq_zero_of_min_max h.2 (isLocalMax_of_deriv_deriv_neg hn dz (cont p)))).elim
    · exact hp
  · have dz := h.2.deriv_eq_zero
    rcases lt_or_gt_of_ne (simple p ((G.surface.deriv_heightFunction p).symm.trans dz)) with hn | hp
    · exact hn
    · exact (hp.ne' (second_deriv_eq_zero_of_min_max (isLocalMin_of_deriv_deriv_pos hp dz (cont p)) h.2)).elim

/-- The signed event predicates give the interior nondegeneracy hypothesis
used by the slicing theorem, point by point. -/
theorem ColoredRibbonSurface.interior_nondegenerate_of_morse_events {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)
    (extrema : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
      (Event.minimum p).Occurs ∨ (Event.maximum p).Occurs)
    (minima : ∀ p : G.surface.CorePoint, (Event.minimum p).Occurs →
      0 < deriv (deriv (G.surface.heightFunction p.1)) p.2.val)
    (maxima : ∀ p : G.surface.CorePoint, (Event.maximum p).Occurs →
      deriv (deriv (G.surface.heightFunction p.1)) p.2.val < 0) :
    ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 → G.surface.InteriorParameter p ∧
      deriv (deriv (G.surface.heightFunction p.1)) p.2.val ≠ 0 := by
  intro p hp
  rcases extrema p hp with h|h
  · exact ⟨h.1,(minima p h).ne'⟩
  · exact ⟨h.1,(maxima p h).ne⟩

end Turaev94.RibbonGraphs
