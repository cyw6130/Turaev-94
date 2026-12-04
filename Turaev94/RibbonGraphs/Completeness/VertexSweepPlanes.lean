/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.PolygonalSweep
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas

/-!
# Separating plane events of a vertex sweep

For a fixed starting vertex, a simultaneous hit of two distinct event planes puts
the terminal vertex on another proper affine plane. Avoiding finitely many such
planes gives a straight sweep with simple, separate plane hits. An intermediate
vertex can be chosen in any prescribed ball for two fixed regular endpoints.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.SweepEdge

open Set Filter
open scoped Topology

private theorem dense_off_plane (L : Space →ᵃ[ℝ] ℝ) {b : Space} (hb : L b ≠ 0) :
    Dense {x | L x ≠ 0} := by
  intro x
  by_cases hx : L x = 0
  · apply mem_closure_iff_nhds.mpr
    intro U hU
    have path : Continuous (AffineMap.lineMap (k := ℝ) x b) :=
      (AffineMap.lineMap (k := ℝ) x b).continuous_of_finiteDimensional
    have start : ∀ᶠ t in 𝓝 (0:ℝ), AffineMap.lineMap x b t ∈ U :=
      path.continuousAt (by simpa only [AffineMap.lineMap_apply_zero] using hU)
    obtain ⟨t,ht,hpos⟩ := ((start.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
    refine ⟨AffineMap.lineMap x b t,ht,?_⟩
    change L (AffineMap.lineMap x b t) ≠ 0
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hx, mul_zero, zero_add]
    exact mul_ne_zero hpos.ne' hb
  · exact subset_closure hx

private theorem dense_avoid {ι : Type*} [Finite ι] (A : ι → Space →ᵃ[ℝ] ℝ)
    (h : ∀ i, ∃ x, A i x ≠ 0) : Dense {q | ∀ i, A i q ≠ 0} := by
  have eq : {q | ∀ i, A i q ≠ 0} = ⋂ i, {q | A i q ≠ 0} := by ext; simp
  rw [eq]
  rw [← sInter_range]
  apply (finite_range _).dense_sInter
  · rintro _ ⟨i,rfl⟩
    exact isOpen_ne_fun (A i).continuous_of_finiteDimensional continuous_const
  · rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := h i
    exact dense_off_plane (A i) hx


private def coincidencePlane (L M : Space →ᵃ[ℝ] ℝ) (p : Space) : Space →ᵃ[ℝ] ℝ :=
  L p • M - M p • L

private theorem coincidencePlane_nonzero {L M : Space →ᵃ[ℝ] ℝ} {p : Space}
    (hl : L p ≠ 0) (hm : M p ≠ 0) (distinct : {x | L x = 0} ≠ {x | M x = 0}) :
    ∃ x, coincidencePlane L M p x ≠ 0 := by
  by_contra! no
  apply distinct
  ext x
  have eq : L p * M x - M p * L x = 0 := no x
  constructor
  · intro h
    change L x = 0 at h
    rw [h,mul_zero,sub_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left hl
  · intro h
    change M x = 0 at h
    rw [h,mul_zero,zero_sub,neg_eq_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left hm

private theorem dense_separated_targets {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty κ]
    (L : ι → Space →ᵃ[ℝ] ℝ)
    (distinct : Pairwise fun i j ↦ {x | L i x = 0} ≠ {x | L j x = 0})
    (p : κ → Space) (hp : ∀ k i, L i (p k) ≠ 0) :
    Dense {q | (∀ i, L i q ≠ 0) ∧
      ∀ k i j, i ≠ j → coincidencePlane (L i) (L j) (p k) q ≠ 0} := by
  let pairs := {a : ι × ι // a.1 ≠ a.2}
  let A : ι ⊕ (κ × pairs) → Space →ᵃ[ℝ] ℝ
    | .inl i => L i
    | .inr (k,a) => coincidencePlane (L a.val.1) (L a.val.2) (p k)
  have dense := dense_avoid A (fun i ↦ by
    cases i with
    | inl j =>
      obtain ⟨k⟩ := ‹Nonempty κ›
      exact ⟨p k,hp k j⟩
    | inr a => exact coincidencePlane_nonzero (hp a.1 _) (hp a.1 _) (distinct a.2.property))
  apply dense.mono
  intro q h
  change ∀ u, A u q ≠ 0 at h
  exact ⟨fun i ↦ h (.inl i),fun k i j ne ↦ h (.inr (k,⟨(i,j),ne⟩))⟩

private theorem plane_hit {L : Space →ᵃ[ℝ] ℝ} {p q : Space} {t : ℝ}
    (hit : L (AffineMap.lineMap p q t) = 0) : t * (L q-L p) = -L p := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring'] at hit
  linarith only [hit]

/-- One target in any prescribed neighborhood gives separated hits from every member of
a finite family of starting vertices. Each hit has nonzero time derivative and the sweep misses every plane
at its terminal vertex. -/
theorem exists_separated_plane_sweeps {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty κ]
    (L : ι → Space →ᵃ[ℝ] ℝ)
    (distinct : Pairwise fun i j ↦ {x | L i x = 0} ≠ {x | L j x = 0})
    (p : κ → Space) (hp : ∀ k i, L i (p k) ≠ 0) {b : Space} {U : Set Space} (hU : U ∈ 𝓝 b) :
    ∃ q ∈ U, (∀ i, L i q ≠ 0) ∧ ∀ k i t, L i (AffineMap.lineMap (p k) q t) = 0 →
      deriv (fun s : ℝ ↦ L i (AffineMap.lineMap (p k) q s)) t ≠ 0 ∧
      ∀ j s, L j (AffineMap.lineMap (p k) q s) = 0 → (s = t ↔ j = i) := by
  obtain ⟨q,⟨off,separate⟩,mem⟩ := (dense_separated_targets L distinct p hp).inter_nhds_nonempty hU
  refine ⟨q,mem,off,fun k i t ht ↦ ?_⟩
  have ti := plane_hit ht
  have slope : L i q-L i (p k) ≠ 0 := by
    intro eq
    rw [eq,mul_zero] at ti
    exact hp k i (neg_eq_zero.mp ti.symm)
  constructor
  · simp only [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
    have hd := (((hasDerivAt_id t).mul_const (L i q-L i (p k))).add_const (L i (p k))).deriv
    simp only [id_eq,one_mul] at hd
    rwa [hd]
  · intro j s hj
    constructor
    · rintro rfl
      by_contra ne
      apply separate k j i ne
      change L j (p k) * L i q - L i (p k) * L j q = 0
      have tj := plane_hit hj
      linear_combination (L i q - L i (p k)) * tj - (L j q - L j (p k)) * ti
    · rintro rfl
      exact mul_right_cancel₀ slope ((plane_hit hj).trans ti.symm)

end Turaev94.RibbonGraphs.SweepEdge
