/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.MorseHeight
public import Turaev94.RibbonGraphs.Projection
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Relative Morse perturbation of all ribbon cores

A single smooth ambient isotopy fixed on both boundary planes gives nondegenerate
height extrema on all interior band and annular core parameters. The two horizontal
tilt coefficients can be chosen in any prescribed neighborhood of zero. For an
annulus, the angular seam is an interior point of its periodic smooth curve.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set MeasureTheory Filter
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

theorem contDiff_coreCurve (r : G.Strand) : ContDiff ℝ ∞ (G.coreCurve r) := by
  cases r with
  | inl b => exact (G.band b).smooth.comp (contDiff_const.prodMk contDiff_id)
  | inr a => exact (G.annulus a).smooth.comp (contDiff_id.prodMk contDiff_const)

/-- The middle line of an immersed chart has nonzero velocity, including at the seam. -/
theorem deriv_coreCurve_ne_zero (p : G.CorePoint) : deriv (G.coreCurve p.1) p.2.val ≠ 0 := by
  obtain ⟨b | a, t⟩ := p
  · let B := G.band b
    have hs : ((1/2 : ℝ), t.val) ∈ unitSquare := ⟨by norm_num, t.property⟩
    have hd := ((B.smooth.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t.val
      ((hasDerivAt_const t.val (1/2 : ℝ)).prodMk (hasDerivAt_id t.val))
    change deriv (B.param ∘ (fun v : ℝ ↦ (1/2, v))) t.val ≠ 0
    simp only [id_eq] at hd
    rw [hd.deriv]
    exact fun h ↦ one_ne_zero (congrArg Prod.snd (B.immersion _ hs (h.trans (map_zero _).symm)))
  · let A := G.annulus a
    have ht : t.val ∈ Ico (0 : ℝ) 1 := t.property
    have hs : (t.val, (1/2 : ℝ)) ∈ unitSquare := ⟨⟨ht.1, ht.2.le⟩, by norm_num⟩
    have hd := ((A.smooth.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t.val
      ((hasDerivAt_id t.val).prodMk (hasDerivAt_const t.val (1/2 : ℝ)))
    change deriv (A.param ∘ (fun v : ℝ ↦ (v, 1/2))) t.val ≠ 0
    simp only [id_eq] at hd
    rw [hd.deriv]
    exact fun h ↦ one_ne_zero (congrArg Prod.fst (A.immersion _ hs (h.trans (map_zero _).symm)))

/-- A middle point of a band can lie on a boundary plane only at a free base. -/
theorem core_height_interior {p : G.CorePoint} (hp : G.InteriorParameter p) :
    (G.coreCurve p.1 p.2.val).2.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨b | a, t⟩ := p
  · let x := (G.band b).param (1/2, t.val)
    have ht : t.val ∈ Ioo (0 : ℝ) 1 := hp
    have hs : ((1/2 : ℝ), t.val) ∈ unitSquare := ⟨by norm_num, t.property⟩
    have hband : x ∈ (G.band b).support := mem_image_of_mem _ hs
    have hG : x ∈ G.support := Or.inl (Or.inl (mem_iUnion.mpr ⟨b, hband⟩))
    have hi := G.in_slab x hG
    have free : ¬ (x.2.2 = 0 ∨ x.2.2 = 1) := by
      intro h
      obtain ⟨b', e, hb', _⟩ := G.exists_free_base hG h
      obtain rfl : b = b' := by
        by_contra ne
        exact disjoint_left.mp (G.disjoint_bands ne) hband ((G.band b').base_subset_support e hb')
      obtain ⟨u, hu, he⟩ := hb'
      have he' : (u, e.coordinate) ∈ unitSquare := ⟨hu, by cases e <;> norm_num [Base.coordinate]⟩
      have eq := congrArg Prod.snd ((G.band b).embedding he' hs he)
      cases e with
      | bottom => exact ht.1.ne eq
      | top => exact ht.2.ne eq.symm
    exact ⟨hi.1.lt_of_ne (fun h ↦ free (.inl h.symm)), hi.2.lt_of_ne (fun h ↦ free (.inr h))⟩
  · have ht : t.val ∈ Ico (0 : ℝ) 1 := t.property
    apply G.annulus_interior a
    exact mem_image_of_mem _ (show (t.val, (1/2 : ℝ)) ∈ unitSquare from
      ⟨⟨ht.1, ht.2.le⟩, by norm_num⟩)

/-- The actual height of a core after the terminal diffeomorphism of a tilt. -/
noncomputable def tiltedHeight (a : ℝ × ℝ) (r : G.Strand) (v : ℝ) : ℝ :=
  ((HeightTilt.ambientIsotopy a).endpoint (G.coreCurve r v)).2.2

/-- At least one of the three scalar coordinate derivatives of a core is nonzero. -/
theorem core_velocity_ne_zero (p : G.CorePoint) :
    let c := G.coreCurve p.1
    let τ := p.2.val
    deriv (fun v ↦ (c v).1) τ ≠ 0 ∨ deriv (fun v ↦ (c v).2.1) τ ≠ 0 ∨
      deriv (fun v ↦ (c v).2.2) τ ≠ 0 := by
  dsimp only
  let τ := p.2.val
  have hc := G.contDiff_coreCurve p.1
  by_contra! he
  have hd := ((hc.fst.differentiable (by decide) τ).hasDerivAt.prodMk
    ((hc.snd.fst.differentiable (by decide) τ).hasDerivAt.prodMk
      (hc.snd.snd.differentiable (by decide) τ).hasDerivAt)).deriv
  exact G.deriv_coreCurve_ne_zero p (hd.trans (Prod.ext he.1 (Prod.ext he.2.1 he.2.2)))

/-- Almost every common ambient tilt gives Morse height at all interior parameters. -/
theorem ae_nondegenerate_tiltedHeight :
    ∀ᵐ a : ℝ × ℝ, ∀ p : G.CorePoint, G.InteriorParameter p →
      deriv (G.tiltedHeight a p.1) p.2.val = 0 →
      deriv (deriv (G.tiltedHeight a p.1)) p.2.val ≠ 0 := by
  have good (r : G.Strand) := HeightTilt.ae_height_critical_nondegenerate
    (fun v ↦ (G.coreCurve r v).1) (fun v ↦ (G.coreCurve r v).2.1)
    (fun v ↦ (G.coreCurve r v).2.2) (G.contDiff_coreCurve r).fst
    (G.contDiff_coreCurve r).snd.fst (G.contDiff_coreCurve r).snd.snd
  filter_upwards [ae_all_iff.mpr good] with a ha p hp
  let c := G.coreCurve p.1
  let τ := p.2.val
  have eq : G.tiltedHeight a p.1 = fun v ↦
      HeightTilt.height (a.1 * (c v).1 + a.2 * (c v).2.1) (c v).2.2 := by
    funext v
    simp only [tiltedHeight, HeightTilt.endpoint_apply, c]
  rw [eq]
  exact ha p.1 τ (G.core_height_interior hp) (G.core_velocity_ne_zero p)

/-- Arbitrarily small coefficients give one boundary-fixing isotopy for which every
interior critical point is a nondegenerate local minimum or maximum. -/
theorem exists_tiltedHeight_morse {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ × ℝ, ‖a‖ < ε ∧ ∀ p : G.CorePoint, G.InteriorParameter p →
      let f := G.tiltedHeight a p.1
      deriv f p.2.val = 0 →
      (IsLocalMin f p.2.val ∧ 0 < deriv (deriv f) p.2.val) ∨
      (IsLocalMax f p.2.val ∧ deriv (deriv f) p.2.val < 0) := by
  obtain ⟨a, ha, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure (ℝ × ℝ)) 0 hε).ne'
    (ae_restrict_of_ae G.ae_nondegenerate_tiltedHeight)
  refine ⟨a, ?_, fun p hp hcrit ↦ ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using ha
  · have cont : ContinuousAt (G.tiltedHeight a p.1) p.2.val :=
      ((HeightTilt.ambientIsotopy a).differentiable_endpoint.continuous.comp
        (G.contDiff_coreCurve p.1).continuous).snd.snd.continuousAt
    rcases lt_or_gt_of_ne (hg p hp hcrit) with hn | hn
    · exact Or.inr ⟨isLocalMax_of_deriv_deriv_neg hn hcrit cont, hn⟩
    · exact Or.inl ⟨isLocalMin_of_deriv_deriv_pos hn hcrit cont, hn⟩

end Turaev94.RibbonGraphs.RibbonSurface
