/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.PolygonalSweep
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.DeriveFintype

/-!
# Overcrossings in the straight part of a polygonal sweep

Strict inequalities in the two affine parameters distinguish interior intersections
from vertex hits and intersections of the extensions of the edges. A further strict
inequality tests depth in the convention that the overpass has smaller ambient `y`.
Clearing denominators gives polynomial tests even when an edge pair stays parallel.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.SweepEdge

open Polynomial Set Filter
open scoped Topology

noncomputable section

/-- At time `t` the open segment of `E` passes transversely over that of `F`. -/
def Overcrossing (E F : SweepEdge) (t : ℝ) : Prop :=
  (E.det F).eval t ≠ 0 ∧ ∃ u ∈ Ioo (0:ℝ) 1, ∃ v ∈ Ioo (0:ℝ) 1,
    picture (E.point t u) = picture (F.point t v) ∧ (E.point t u).2.1 < (F.point t v).2.1

private theorem det_swap (E F : SweepEdge) : F.det E = -E.det F := by
  unfold det
  ring

private theorem picture_eq_of_parameters (E F : SweepEdge) {t u v : ℝ}
    (hd : (E.det F).eval t ≠ 0)
    (hu : u * (E.det F).eval t = (F.incidence (picture E.fixed)).eval t)
    (hv : v * (E.det F).eval t = -(E.incidence (picture F.fixed)).eval t) :
    picture (E.point t u) = picture (F.point t v) := by
  rw [E.point_eq, F.point_eq]
  apply Prod.ext
  all_goals
    dsimp only [picture]
    apply mul_right_cancel₀ hd
    simp only [det, incidence, eval_sub, eval_mul, eval_C, picture] at hu hv ⊢
  · linear_combination E.dx.eval t * hu - F.dx.eval t * hv
  · linear_combination E.dz.eval t * hu - F.dz.eval t * hv

private theorem pos_times_det {d x n : ℝ} (hd : d ≠ 0) (h : x*d = n) :
    0 < n*d ↔ 0 < x := by
  rw [← h, mul_assoc, ← sq]
  exact mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hd)

/-- Five polynomial inequalities test the two open-segment parameters and overpass depth. -/
theorem overcrossing_iff (E F : SweepEdge) (t : ℝ) :
    let d := E.det F
    let n := F.incidence (picture E.fixed)
    let m := -E.incidence (picture F.fixed)
    let gap := C (F.fixed.2.1 - E.fixed.2.1) * d + m * F.dy - n * E.dy
    E.Overcrossing F t ↔
      0 < (n*d).eval t ∧ 0 < ((d-n)*d).eval t ∧
      0 < (m*d).eval t ∧ 0 < ((d-m)*d).eval t ∧ 0 < (gap*d).eval t := by
  intro d n m gap
  have tests (u v : ℝ) (hd : d.eval t ≠ 0) (hu : u*d.eval t = n.eval t)
      (hv : v*d.eval t = m.eval t) :
      (0 < (n*d).eval t ∧ 0 < ((d-n)*d).eval t ∧
       0 < (m*d).eval t ∧ 0 < ((d-m)*d).eval t ∧ 0 < (gap*d).eval t) ↔
      u ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1 ∧ (E.point t u).2.1 < (F.point t v).2.1 := by
    have rest {x k : ℝ} (h : x*d.eval t = k) :
        0 < (d.eval t - k) * d.eval t ↔ x < 1 := by
      rw [pos_times_det (x := 1-x) hd (by rw [sub_mul, one_mul, h]), sub_pos]
    have depth : ((F.point t v).2.1 - (E.point t u).2.1) * d.eval t = gap.eval t := by
      rw [F.point_eq, E.point_eq]
      simp only [gap, eval_sub, eval_add, eval_mul, eval_C]
      linear_combination F.dy.eval t * hv - E.dy.eval t * hu
    simp only [eval_mul, eval_sub, pos_times_det hd hu, pos_times_det hd hv, rest hu, rest hv,
      pos_times_det hd depth, sub_pos, mem_Ioo, and_assoc]
  constructor
  · rintro ⟨hd,u,hu,v,hv,h,depth⟩
    have m_eq := F.mul_det_eq_incidence E h.symm
    rw [det_swap E F, eval_neg, mul_neg, neg_eq_iff_eq_neg] at m_eq
    exact (tests u v hd (E.mul_det_eq_incidence F h) (by simpa only [m, eval_neg] using m_eq)).mpr
      ⟨hu,hv,depth⟩
  · intro h
    have hd : d.eval t ≠ 0 := by
      intro e
      have := h.1
      rw [eval_mul, e, mul_zero] at this
      exact lt_irrefl _ this
    let u := n.eval t / d.eval t
    let v := m.eval t / d.eval t
    have hu : u*d.eval t = n.eval t := div_mul_cancel₀ _ hd
    have hv : v*d.eval t = m.eval t := div_mul_cancel₀ _ hd
    obtain ⟨hi,hj,depth⟩ := (tests u v hd hu hv).mp h
    exact ⟨hd,u,hi,v,hj,picture_eq_of_parameters E F hd hu
      (by simpa only [m, eval_neg] using hv),depth⟩

private theorem eventually_pos_iff (P : ℝ[X]) {t : ℝ} (ht : t ∉ P.roots.toFinset) :
    ∀ᶠ s in 𝓝 t, (0 < P.eval s ↔ 0 < P.eval t) := by
  by_cases h : P = 0
  · subst P
    exact Eventually.of_forall fun s ↦ by simp
  have ne : P.eval t ≠ 0 := fun hz ↦ ht (Multiset.mem_toFinset.mpr ((mem_roots h).mpr hz))
  rcases ne.lt_or_gt with neg | pos
  · exact (P.continuous.continuousAt.eventually_lt continuousAt_const neg).mono fun _ hs ↦
      iff_of_false hs.not_gt neg.not_gt
  · exact (continuousAt_const.eventually_lt P.continuous.continuousAt pos).mono fun _ hs ↦
      iff_of_true hs pos

private theorem exists_finset_tests (L : Finset ℝ[X]) :
    ∃ T : Finset ℝ, ∀ t ∉ T, ∀ᶠ s in 𝓝 t, ∀ P ∈ L, (0 < P.eval s ↔ 0 < P.eval t) := by
  classical
  refine ⟨L.biUnion (fun P ↦ P.roots.toFinset), fun t ht ↦ L.eventually_all.mpr fun P hP ↦ ?_⟩
  exact eventually_pos_iff P fun h ↦ ht (Finset.mem_biUnion.mpr ⟨P,hP,h⟩)

private theorem exists_finset_pair (E F : SweepEdge) :
    ∃ T : Finset ℝ, ∀ t ∉ T, ∀ᶠ s in 𝓝 t, E.Overcrossing F s ↔ E.Overcrossing F t := by
  classical
  let d := E.det F
  let n := F.incidence (picture E.fixed)
  let m := -E.incidence (picture F.fixed)
  let gap := C (F.fixed.2.1 - E.fixed.2.1) * d + m * F.dy - n * E.dy
  let L : Finset ℝ[X] := {n*d, (d-n)*d, m*d, (d-m)*d, gap*d}
  obtain ⟨T,localTests⟩ := exists_finset_tests L
  refine ⟨T,fun t ht ↦ ?_⟩
  filter_upwards [localTests t ht] with s hs
  simp only [overcrossing_iff]
  exact and_congr (hs (n*d) (by simp [L])) (and_congr (hs ((d-n)*d) (by simp [L]))
    (and_congr (hs (m*d) (by simp [L])) (and_congr (hs ((d-m)*d) (by simp [L]))
      (hs (gap*d) (by simp [L])))))

/-- A finite edge family has locally constant transverse, depth-labelled interior crossings
off one finite time set. Incidences and parallelisms that persist throughout are allowed. -/
theorem exists_finset_overcrossings {ι : Type*} [Finite ι] (E : ι → SweepEdge) :
    ∃ T : Finset ℝ, ∀ t ∉ T, ∀ᶠ s in 𝓝 t, ∀ i j,
      (E i).Overcrossing (E j) s ↔ (E i).Overcrossing (E j) t := by
  classical
  let _ := Fintype.ofFinite ι
  choose times stable using fun i j ↦ exists_finset_pair (E i) (E j)
  refine ⟨Finset.univ.biUnion (fun i ↦ Finset.univ.biUnion (times i)),fun t ht ↦ ?_⟩
  exact eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ stable i j t fun h ↦
    ht (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩⟩)

/-- A vertex or an ordered overpass/underpass pair in an indexed family of swept edges. -/
inductive Level (ι : Type*)
  | vertex (i : ι)
  | crossing (over under : ι)
  deriving Fintype

namespace Level

variable {ι : Type*} (E : ι → SweepEdge)

/-- The actual height of a vertex or of a transverse interior overcrossing. -/
def AtHeight : Level ι → ℝ → ℝ → Prop
  | .vertex i, t, z => ((E i).vertex t).2.2 = z
  | .crossing i j, t, z =>
    ((E i).det (E j)).eval t ≠ 0 ∧ ∃ u ∈ Ioo (0:ℝ) 1, ∃ v ∈ Ioo (0:ℝ) 1,
      picture ((E i).point t u) = picture ((E j).point t v) ∧
      ((E i).point t u).2.1 < ((E j).point t v).2.1 ∧ ((E i).point t u).2.2 = z

private def num : Level ι → ℝ[X]
  | .vertex i => C (E i).fixed.2.2 + (E i).dz
  | .crossing i j => (E i).heightNumerator (E j)

private def den : Level ι → ℝ[X]
  | .vertex _ => 1
  | .crossing i j => (E i).det (E j)

private theorem coordinates {a : Level ι} {t z : ℝ} (ha : a.AtHeight E t z) :
    (a.den E).eval t ≠ 0 ∧ z * (a.den E).eval t = (a.num E).eval t := by
  cases a with
  | vertex i =>
    obtain rfl := ha
    have atTip := (E i).point_eq t 1
    rw [point, AffineMap.lineMap_apply_one] at atTip
    refine ⟨by simp [den], ?_⟩
    simpa only [den, eval_one, num, eval_add, eval_C, mul_one, one_mul] using congrArg (fun p : Space ↦ p.2.2) atTip
  | crossing i j =>
    obtain ⟨hn,u,_,v,_,hit,_,rfl⟩ := ha
    exact ⟨hn,(E i).height_mul_det (E j) hit⟩

private theorem exists_height_iff (a : Level ι) (t : ℝ) :
    (∃ z, a.AtHeight E t z) ↔
      match a with
      | .vertex _ => True
      | .crossing i j => (E i).Overcrossing (E j) t := by
  cases a with
  | vertex i => exact iff_true_intro ⟨_,rfl⟩
  | crossing i j =>
    constructor
    · rintro ⟨_,hn,u,hu,v,hv,hit,depth,rfl⟩
      exact ⟨hn,u,hu,v,hv,hit,depth⟩
    · rintro ⟨hn,u,hu,v,hv,hit,depth⟩
      exact ⟨_,hn,u,hu,v,hv,hit,depth,rfl⟩

private def comparison (a b : Level ι) : ℝ[X] :=
  (b.num E * a.den E - a.num E * b.den E) * (a.den E * b.den E)

private theorem lt_iff {a b : Level ι} {t x y : ℝ} (ha : a.AtHeight E t x)
    (hb : b.AtHeight E t y) : x < y ↔ 0 < (comparison E a b).eval t := by
  obtain ⟨na,ea⟩ := coordinates E ha
  obtain ⟨nb,eb⟩ := coordinates E hb
  rw [comparison, eval_mul, eval_sub, eval_mul, eval_mul, eval_mul, ← ea, ← eb,
    pos_times_det (x := y-x) (mul_ne_zero na nb) (by ring), sub_pos]

end Level

/-- Off a finite set, every vertex and every actual overcrossing keeps its strict height
order relative to every other such feature. An absent crossing contributes no height. -/
theorem exists_finset_ordered_levels {ι : Type*} [Finite ι] (E : ι → SweepEdge) :
    ∃ T : Finset ℝ, ∀ t ∉ T, ∀ᶠ s in 𝓝 t, ∀ a b : Level ι,
      (∃ x y, a.AtHeight E s x ∧ b.AtHeight E s y ∧ x < y) ↔
      (∃ x y, a.AtHeight E t x ∧ b.AtHeight E t y ∧ x < y) := by
  classical
  let _ := Fintype.ofFinite ι
  let L := Finset.univ.image (fun p : Level ι × Level ι ↦ Level.comparison E p.1 p.2)
  obtain ⟨U, test⟩ := exists_finset_tests L
  obtain ⟨V, cross⟩ := exists_finset_overcrossings E
  refine ⟨U ∪ V,fun t ht ↦ ?_⟩
  have outside := Finset.notMem_union.mp ht
  filter_upwards [test t outside.1, cross t outside.2] with s hs hc a b
  have exists_iff (i : Level ι) : (∃ z, i.AtHeight E s z) ↔ ∃ z, i.AtHeight E t z := by
    simp only [Level.exists_height_iff]
    cases i with
    | vertex => rfl
    | crossing i j => exact hc i j
  have cmp := hs (Level.comparison E a b) (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩)
  constructor
  · rintro ⟨x,y,hx,hy,lt⟩
    obtain ⟨x',hx'⟩ := (exists_iff a).mp ⟨x,hx⟩
    obtain ⟨y',hy'⟩ := (exists_iff b).mp ⟨y,hy⟩
    exact ⟨x',y',hx',hy',(Level.lt_iff E hx' hy').mpr (cmp.mp ((Level.lt_iff E hx hy).mp lt))⟩
  · rintro ⟨x,y,hx,hy,lt⟩
    obtain ⟨x',hx'⟩ := (exists_iff a).mpr ⟨x,hx⟩
    obtain ⟨y',hy'⟩ := (exists_iff b).mpr ⟨y,hy⟩
    exact ⟨x',y',hx',hy',(Level.lt_iff E hx' hy').mpr (cmp.mpr ((Level.lt_iff E hx hy).mp lt))⟩

end

end Turaev94.RibbonGraphs.SweepEdge
