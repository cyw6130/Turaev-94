/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsPoints
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseCrossings
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Morse critical parameters on the closed core intervals

Interior nondegeneracy implies finiteness and determines the signs at all
occurring minima and maxima. The angular seam is counted only once.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Filter Set
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

theorem periodic_height_deriv {f : ℝ → ℝ} (h : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := fun v ↦
  (deriv_comp_add_const f 1 v).symm.trans (congrArg (fun k : ℝ → ℝ ↦ deriv k v) (funext h))

/-- Height and its derivatives agree at the two lifts of the angular seam. -/
theorem periodic_heightFunction (i : Fin G.annuli) : Function.Periodic (G.heightFunction (.inr i)) 1 :=
  fun v ↦ congrArg (fun p : Space ↦ p.2.2) ((G.annulus i).periodic (1/2) (by norm_num) v)

private theorem finite_morse_zeros_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ v ∈ Icc (0 : ℝ) 1, deriv f v = 0 → deriv (deriv f) v ≠ 0) :
    {v | v ∈ Icc (0 : ℝ) 1 ∧ deriv f v = 0}.Finite := by
  let S := {v | v ∈ Icc (0 : ℝ) 1 ∧ deriv f v = 0}
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hd.continuous continuous_const)
  apply hc.finite
  rw [isDiscrete_iff_nhdsNE]
  intro v hv
  by_contra h
  have hu := (show AccPt v (𝓟 S) from ⟨h⟩).uniqueDiffWithinAt
  have eq : EqOn (deriv f) (fun _ ↦ 0) S := fun _ h ↦ h.2
  have hzero : HasDerivWithinAt (deriv f) 0 S v :=
    (hasDerivWithinAt_const v S (0 : ℝ)).congr eq (eq hv)
  exact hs v hv.1 hv.2 (((hd.differentiable (by decide) v).hasDerivAt.hasDerivWithinAt.derivWithin
    hu).symm.trans (hzero.derivWithin hu))

theorem finite_height_critical_of_nondegenerate
    (hs : ∀ p : G.CorePoint, deriv (G.heightFunction p.1) p.2.val = 0 →
      deriv (deriv (G.heightFunction p.1)) p.2.val ≠ 0) :
    {p : G.CorePoint | deriv (G.heightFunction p.1) p.2.val = 0}.Finite := by
  let S (r : G.Strand) := {v | v ∈ Icc (0 : ℝ) 1 ∧ deriv (G.heightFunction r) v = 0}
  have hS (r : G.Strand) : (S r).Finite := by
    apply finite_morse_zeros_Icc ((G.contDiff_projectedCore r).snd)
    intro v hv h
    cases r with
    | inl b => exact hs ⟨.inl b,v,hv⟩ h
    | inr i =>
      rcases hv.2.lt_or_eq with lt | rfl
      · exact hs ⟨.inr i,v,hv.1,lt⟩ h
      · have hd := periodic_height_deriv (G.periodic_heightFunction i)
        have h₁ := hd 0
        have h₂ := periodic_height_deriv hd 0
        rw [zero_add] at h₁ h₂
        change deriv (deriv (G.heightFunction (.inr i))) 1 ≠ 0
        rw [h₂]
        exact hs ⟨.inr i,0,by exact ⟨le_rfl,zero_lt_one⟩⟩ (h₁.symm.trans h)
  have (r : G.Strand) : Finite (S r) := (hS r).to_subtype
  change Finite {p : G.CorePoint // deriv (G.heightFunction p.1) p.2.val = 0}
  let embed (p : {p : G.CorePoint // deriv (G.heightFunction p.1) p.2.val = 0}) :
      (r : G.Strand) × S r := ⟨p.val.1, p.val.2.val, by
    obtain ⟨⟨b | i, v⟩, hv⟩ := p
    · exact ⟨v.property, hv⟩
    · have h := show v.val ∈ Ico (0 : ℝ) 1 from v.property
      exact ⟨⟨h.1, h.2.le⟩, hv⟩⟩
  apply Finite.of_injective embed
  rintro ⟨⟨r, v, hv⟩, h⟩ ⟨⟨r', v', hv'⟩, h'⟩ he
  change Sigma.mk (β := fun r ↦ ↥(S r)) r ⟨v, _⟩ = Sigma.mk r' ⟨v', _⟩ at he
  cases he
  rfl

end Turaev94.RibbonGraphs.RibbonSurface

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- Finiteness and the signed second-derivative tests needed by the event API. -/
theorem finite_and_extrema_of_morse_cores (G : ColoredRibbonSurface C s t)
    (morse : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
      G.surface.InteriorParameter p ∧ deriv (deriv (G.surface.heightFunction p.1)) p.2.val ≠ 0) :
    {p : G.surface.CorePoint | (G.surface.tangent p).2 = 0}.Finite ∧
    (∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 → (Event.minimum p).Occurs ∨ (Event.maximum p).Occurs) ∧
    (∀ p : G.surface.CorePoint, (Event.minimum p).Occurs → 0 < deriv (deriv (G.surface.heightFunction p.1)) p.2.val) ∧
    ∀ p : G.surface.CorePoint, (Event.maximum p).Occurs → deriv (deriv (G.surface.heightFunction p.1)) p.2.val < 0 := by
  let P := G.surface
  have hc (p : P.CorePoint) : ContinuousAt (P.heightFunction p.1) p.2.val := (P.contDiff_projectedCore (Sigma.fst p)).snd.continuous.continuousAt (x := p.2.val)
  have d p := P.deriv_heightFunction p
  have second {f : ℝ → ℝ} {v : ℝ} (mn : IsLocalMin f v) (mx : IsLocalMax f v) :
      deriv (deriv f) v = 0 := by
    have eq : f =ᶠ[𝓝 v] fun _ ↦ f v := eventuallyEq_of_isMinFilter_of_isMaxFilter mn mx
    simpa using eq.deriv.deriv_eq
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [P.deriv_heightFunction] using P.finite_height_critical_of_nondegenerate
      (fun p h ↦ (morse p ((d p).symm.trans h)).2)
  · intro p hp
    obtain ⟨inter,ne⟩ := morse p hp
    rcases lt_or_gt_of_ne ne with neg | pos
    · exact Or.inr ⟨inter,isLocalMax_of_deriv_deriv_neg neg ((d p).trans hp) (hc p)⟩
    · exact Or.inl ⟨inter,isLocalMin_of_deriv_deriv_pos pos ((d p).trans hp) (hc p)⟩
  · intro p hp
    have stat := hp.2.deriv_eq_zero
    have nr := (morse p ((d p).symm.trans stat)).2
    exact lt_of_not_ge fun nonpos ↦ nr (second hp.2
      (isLocalMax_of_deriv_deriv_neg (nonpos.lt_of_ne nr) stat (hc p)))
  · intro p hp
    have stat := hp.2.deriv_eq_zero
    have nr := (morse p ((d p).symm.trans stat)).2
    exact lt_of_not_ge fun nonneg ↦ nr (second
      (isLocalMin_of_deriv_deriv_pos (nonneg.lt_of_ne nr.symm) stat (hc p)) hp.2)

/-- The picture locations of the critical parameters and crossings form a finite set. -/
theorem finite_point_locations (D : StandardProjection G)
    (hf : {p : G.surface.CorePoint | (G.surface.tangent p).2 = 0}.Finite) :
    ((G.surface.location '' {p : G.surface.CorePoint | (G.surface.tangent p).2 = 0}) ∪
      ((fun pq : G.surface.CorePoint × G.surface.CorePoint ↦ G.surface.location pq.1) ''
      {pq | G.surface.Overcrossing pq.1 pq.2})).Finite :=
  (hf.image _).union (D.finite_overcrossings.image _)

end Turaev94.RibbonGraphs.StandardProjection
