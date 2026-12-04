/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Straight edges in a single-vertex sweep

One endpoint of each incident edge is fixed. The other follows the straight path between
two specified positions. A stationary edge is included by taking those positions equal.
In the picture plane, incidence with a fixed point has degree at most one. The height of
a transverse intersection has homogeneous coordinates of degree at most two. The bounds
include parallel edges at individual times and persistent algebraic coincidences.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Polynomial

noncomputable section

/-- A straight spatial edge from a fixed vertex to a vertex moving along a straight path. -/
structure SweepEdge where
  fixed : Space
  start : Space
  finish : Space

namespace SweepEdge

/-- The moving endpoint at time `t`. -/
def vertex (E : SweepEdge) (t : ℝ) : Space := AffineMap.lineMap E.start E.finish t

/-- The point of affine parameter `u` on the swept edge at time `t`. The segment uses
parameters in the closed unit interval. -/
def point (E : SweepEdge) (t u : ℝ) : Space := AffineMap.lineMap E.fixed (E.vertex t) u

@[simp] theorem vertex_zero (E : SweepEdge) : E.vertex 0 = E.start := AffineMap.lineMap_apply_zero ..
@[simp] theorem vertex_one (E : SweepEdge) : E.vertex 1 = E.finish := AffineMap.lineMap_apply_one ..

/-- Affine displacement from the fixed coordinate `a` to the tip moving from `b` to `c`. -/
def delta (a b c : ℝ) : ℝ[X] := C (b - a) + C (c - b) * X

private theorem natDegree_delta_le (a b c : ℝ) : (delta a b c).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X_le)

/-- Horizontal displacement of the tip from the fixed endpoint in the picture plane. -/
def dx (E : SweepEdge) := delta E.fixed.1 E.start.1 E.finish.1

/-- Depth displacement of the tip from the fixed endpoint. -/
def dy (E : SweepEdge) := delta E.fixed.2.1 E.start.2.1 E.finish.2.1

/-- Height displacement of the tip from the fixed endpoint. -/
def dz (E : SweepEdge) := delta E.fixed.2.2 E.start.2.2 E.finish.2.2

theorem point_eq (E : SweepEdge) (t u : ℝ) :
    E.point t u = (E.fixed.1 + u * E.dx.eval t, E.fixed.2.1 + u * E.dy.eval t,
      E.fixed.2.2 + u * E.dz.eval t) := by
  simp only [point, vertex, AffineMap.lineMap_apply_module', dx, dy, dz, delta, eval_add, eval_C,
    eval_mul, eval_X]
  ext <;> dsimp <;> ring

/-- Signed area testing whether the supporting line contains a fixed picture point. -/
def incidence (E : SweepEdge) (p : ℝ × ℝ) : ℝ[X] :=
  C (E.fixed.1 - p.1) * E.dz - C (E.fixed.2.2 - p.2) * E.dx

theorem eval_incidence (E : SweepEdge) (p : ℝ × ℝ) (t : ℝ) :
    (E.incidence p).eval t =
      pictureArea (picture E.fixed - p) ((E.dx.eval t, E.dz.eval t)) := by
  simp only [incidence, eval_sub, eval_mul, eval_C, pictureArea, picture, Prod.fst_sub,
    Prod.snd_sub]

theorem incidence_eq_zero_of_hit (E : SweepEdge) {p : ℝ × ℝ} {t u : ℝ}
    (hit : picture (E.point t u) = p) : (E.incidence p).eval t = 0 := by
  rw [← hit, E.point_eq, eval_incidence]
  dsimp [picture, pictureArea]
  ring

private theorem natDegree_incidence_le (E : SweepEdge) (p : ℝ × ℝ) :
    (E.incidence p).natDegree ≤ 1 :=
  (natDegree_sub_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans (natDegree_delta_le ..))
    ((natDegree_C_mul_le ..).trans (natDegree_delta_le ..)))

/-- Starting off the supporting line rules out persistent collinearity. Over the whole
sweep a fixed projected vertex, crossing, or coupon center is hit at most once. -/
theorem subsingleton_hit_times (E : SweepEdge) (p : ℝ × ℝ) {t₀ : ℝ}
    (off : (E.incidence p).eval t₀ ≠ 0) :
    {t : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, picture (E.point t u) = p}.Subsingleton := by
  classical
  let P := E.incidence p
  have hn : P ≠ 0 := fun h ↦ off (by change P.eval t₀ = 0; rw [h, eval_zero])
  have bound := (P.roots.toFinset_card_le.trans P.card_roots').trans (E.natDegree_incidence_le p)
  intro t ht s hs
  obtain ⟨u, _, hu⟩ := ht
  obtain ⟨v, _, hv⟩ := hs
  exact Finset.card_le_one_iff.mp bound
    (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (E.incidence_eq_zero_of_hit hu)))
    (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (E.incidence_eq_zero_of_hit hv)))

/-- Determinant of the two projected edge directions. -/
def det (E F : SweepEdge) : ℝ[X] := E.dx * F.dz - E.dz * F.dx

/-- Numerator of the height of the intersection, with denominator `E.det F`. -/
def heightNumerator (E F : SweepEdge) : ℝ[X] :=
  C E.fixed.2.2 * E.det F + F.incidence (picture E.fixed) * E.dz

private theorem natDegree_det_le (E F : SweepEdge) : (E.det F).natDegree ≤ 2 :=
  (natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le_of_le (natDegree_delta_le ..) (natDegree_delta_le ..))
    (natDegree_mul_le_of_le (natDegree_delta_le ..) (natDegree_delta_le ..)))

private theorem natDegree_heightNumerator_le (E F : SweepEdge) :
    (E.heightNumerator F).natDegree ≤ 2 :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans (E.natDegree_det_le F))
    (natDegree_mul_le_of_le (F.natDegree_incidence_le _) (natDegree_delta_le ..))

/-- Cramer's rule in the picture plane, also valid as a product identity at parallelism. -/
theorem mul_det_eq_incidence (E F : SweepEdge) {t u v : ℝ}
    (h : picture (E.point t u) = picture (F.point t v)) :
    u * (E.det F).eval t = (F.incidence (picture E.fixed)).eval t := by
  rw [E.point_eq, F.point_eq] at h
  have hx := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  dsimp [picture] at hx hz
  simp only [det, incidence, eval_sub, eval_mul, eval_C, picture]
  linear_combination (F.dz.eval t) * hx - (F.dx.eval t) * hz

theorem height_mul_det (E F : SweepEdge) {t u v : ℝ}
    (h : picture (E.point t u) = picture (F.point t v)) :
    (E.point t u).2.2 * (E.det F).eval t = (E.heightNumerator F).eval t := by
  have hc := E.mul_det_eq_incidence F h
  rw [E.point_eq]
  simp only [heightNumerator, eval_add, eval_mul, eval_C]
  linear_combination (E.dz.eval t) * hc

/-- Polynomial obtained by clearing denominators between two intersection heights. -/
def heightDifference (A B E F : SweepEdge) : ℝ[X] :=
  A.heightNumerator B * E.det F - E.heightNumerator F * A.det B

theorem eval_heightDifference (A B E F : SweepEdge) {t a b u v : ℝ}
    (hab : picture (A.point t a) = picture (B.point t b))
    (hef : picture (E.point t u) = picture (F.point t v)) :
    (heightDifference A B E F).eval t =
      ((A.point t a).2.2 - (E.point t u).2.2) * (A.det B).eval t * (E.det F).eval t := by
  simp only [heightDifference, eval_sub, eval_mul, ← A.height_mul_det B hab, ← E.height_mul_det F hef]
  ring

/-- If two transverse intersections differ in height at one time, their height coincidences
at all times are contained in a set of at most four roots. -/
theorem exists_finset_height_coincidences (A B E F : SweepEdge) {s a b u v : ℝ}
    (hab : picture (A.point s a) = picture (B.point s b))
    (hef : picture (E.point s u) = picture (F.point s v))
    (h₁ : (A.det B).eval s ≠ 0) (h₂ : (E.det F).eval s ≠ 0)
    (hne : (A.point s a).2.2 ≠ (E.point s u).2.2) :
    ∃ T : Finset ℝ, T.card ≤ 4 ∧ ∀ t i j k l,
      picture (A.point t i) = picture (B.point t j) →
      picture (E.point t k) = picture (F.point t l) →
      (A.point t i).2.2 = (E.point t k).2.2 → t ∈ T := by
  classical
  let P := heightDifference A B E F
  have hn : P ≠ 0 := by
    intro h
    have z : P.eval s = 0 := by rw [h, eval_zero]
    change (heightDifference A B E F).eval s = 0 at z
    rw [eval_heightDifference A B E F hab hef] at z
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) h₁) h₂ z
  have deg : P.natDegree ≤ 4 :=
    (natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le_of_le (A.natDegree_heightNumerator_le B) (E.natDegree_det_le F))
      (natDegree_mul_le_of_le (E.natDegree_heightNumerator_le F) (A.natDegree_det_le B)))
  refine ⟨P.roots.toFinset, (P.roots.toFinset_card_le.trans P.card_roots').trans deg, ?_⟩
  intro t i j k l hi hk eq
  apply Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_)
  change (heightDifference A B E F).eval t = 0
  rw [eval_heightDifference A B E F hi hk, eq, sub_self, zero_mul, zero_mul]

end SweepEdge

end

end Turaev94.RibbonGraphs
