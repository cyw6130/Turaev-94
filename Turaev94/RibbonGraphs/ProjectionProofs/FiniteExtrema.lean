/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.RegularEnds
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.TangentCone.DimOne

/-!
# Finitely many extrema after a relative ambient perturbation

Simple critical points are isolated on a compact parameter interval. An annular
core is periodic, so nondegeneracy at the seam also excludes accumulation at the
omitted upper endpoint of its fundamental interval. This gives finiteness for all
strands of the surface under the same boundary-fixing isotopy.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

theorem contDiff_tiltedHeight (a : ℝ × ℝ) (r : G.Strand) :
    ContDiff ℝ ∞ (G.tiltedHeight a r) :=
  ((HeightTilt.ambientIsotopy a).smooth.comp
    (contDiff_const.prodMk (G.contDiff_coreCurve r))).snd.snd

private theorem periodic_deriv {f : ℝ → ℝ} (h : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := fun v ↦
  (deriv_comp_add_const f 1 v).symm.trans (congrArg (fun k : ℝ → ℝ ↦ deriv k v) (funext h))

/-- The height of a tilted annular core extends across its angular seam periodically. -/
theorem periodic_tiltedHeight (a : ℝ × ℝ) (i : Fin G.annuli) :
    Function.Periodic (G.tiltedHeight a (.inr i)) 1 := fun v ↦
  congrArg (fun p ↦ ((HeightTilt.ambientIsotopy a).endpoint p).2.2)
    ((G.annulus i).periodic (1/2) (by norm_num) v)

private theorem finite_critical_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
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

private theorem finite_tilted_critical (a : ℝ × ℝ)
    (hs : ∀ p : G.CorePoint, deriv (G.tiltedHeight a p.1) p.2.val = 0 →
      deriv (deriv (G.tiltedHeight a p.1)) p.2.val ≠ 0) :
    {p : G.CorePoint | deriv (G.tiltedHeight a p.1) p.2.val = 0}.Finite := by
  let S (r : G.Strand) := {v | v ∈ Icc (0 : ℝ) 1 ∧ deriv (G.tiltedHeight a r) v = 0}
  have hS (r : G.Strand) : (S r).Finite := by
    apply finite_critical_Icc (G.contDiff_tiltedHeight a r)
    intro v hv h
    cases r with
    | inl b => exact hs ⟨.inl b,v,hv⟩ h
    | inr i =>
      rcases hv.2.lt_or_eq with lt | rfl
      · exact hs ⟨.inr i,v,hv.1,lt⟩ h
      · have hd := periodic_deriv (G.periodic_tiltedHeight a i)
        have h₁ := hd 0
        have h₂ := periodic_deriv hd 0
        rw [zero_add] at h₁ h₂
        rw [h₂]
        exact hs ⟨.inr i,0,by exact ⟨le_rfl,zero_lt_one⟩⟩ (h₁.symm.trans h)
  have (r : G.Strand) : Finite (S r) := (hS r).to_subtype
  change Finite {p : G.CorePoint // deriv (G.tiltedHeight a p.1) p.2.val = 0}
  let embed (p : {p : G.CorePoint // deriv (G.tiltedHeight a p.1) p.2.val = 0}) :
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

/-- A tilt with arbitrarily small coefficients gives finitely many critical parameters.
Every critical parameter is interior and is a local minimum or maximum with the
corresponding strict sign of the second derivative. -/
theorem exists_tiltedHeight_finite_extrema {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ × ℝ, ‖a‖ < ε ∧
      {p : G.CorePoint | deriv (G.tiltedHeight a p.1) p.2.val = 0}.Finite ∧
      ∀ p : G.CorePoint, let f := G.tiltedHeight a p.1
        deriv f p.2.val = 0 → G.InteriorParameter p ∧
        ((IsLocalMin f p.2.val ∧ 0 < deriv (deriv f) p.2.val) ∨
          (IsLocalMax f p.2.val ∧ deriv (deriv f) p.2.val < 0)) := by
  obtain ⟨a, ha, hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure (ℝ × ℝ)) 0 hε).ne'
    (ae_restrict_of_ae G.ae_tiltedHeight_critical)
  refine ⟨a, ?_, G.finite_tilted_critical a (fun p h ↦ (hm p h).2), fun p h ↦ ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using ha
  · have hc := (G.contDiff_tiltedHeight a p.1).continuous.continuousAt (x := p.2.val)
    refine ⟨(hm p h).1, ?_⟩
    rcases lt_or_gt_of_ne (hm p h).2 with neg | pos
    · exact Or.inr ⟨isLocalMax_of_deriv_deriv_neg neg h hc, neg⟩
    · exact Or.inl ⟨isLocalMin_of_deriv_deriv_pos pos h hc, pos⟩

end Turaev94.RibbonGraphs.RibbonSurface
