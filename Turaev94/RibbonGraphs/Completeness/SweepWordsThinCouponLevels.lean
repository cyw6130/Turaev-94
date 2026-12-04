/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.PolygonalCrossings
public import Turaev94.RibbonGraphs.Completeness.RoundedVertexSweep

/-!
# Strand events at prescribed coupon center heights

A straight overcrossing meets a fixed level only at roots of its height
polynomial. On a moving corner the corresponding extremum is a tangency to
the horizontal line. At regular times the finite set of distinct levels has
a common clearance that persists locally along continuous branches.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Polynomial
open scoped Topology

/-- A single exceptional set for all straight crossings and coupon centers.
The alternative of an identically equal supporting-line height is explicit.
Pairs of parallel or unused edges impose no general-position hypotheses. -/
theorem SweepEdge.exists_finset_crossings_at_centers {ι κ : Type*} [Finite ι] [Finite κ]
    (E : ι → SweepEdge) (c : κ → ℝ) :
    ∃ T : Finset ℝ, ∀ t i j u v q,
      picture ((E i).point t u) = picture ((E j).point t v) →
      ((E i).point t u).2.2 = c q → t ∈ T ∨
        (E i).heightNumerator (E j) = C (c q) * (E i).det (E j) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let P (i j : ι) (q : κ) := (E i).heightNumerator (E j) - C (c q) * (E i).det (E j)
  let T := Finset.univ.biUnion fun k : ι × ι × κ ↦ (P k.1 k.2.1 k.2.2).roots.toFinset
  refine ⟨T,fun t i j u v q hit height ↦ ?_⟩
  by_cases zero : P i j q = 0
  · exact Or.inr (sub_eq_zero.mp zero)
  left
  apply Finset.mem_biUnion.mpr ⟨(i,j,q),Finset.mem_univ _,?_⟩
  apply Multiset.mem_toFinset.mpr ((mem_roots zero).mpr ?_)
  change ((E i).heightNumerator (E j) - C (c q) * (E i).det (E j)).eval t = 0
  simp only [eval_sub,eval_mul,eval_C,← (E i).height_mul_det (E j) hit,height,sub_self]

/-- Finitely many moving central windows and marked heights give a common
finite exceptional set for all critical contacts with those heights. -/
theorem RoundedCorner.exists_finset_critical_at_centers {ι κ : Type*} [Finite ι] [Finite κ]
    (l r p v : ι → ℝ) (c : κ → ℝ) (hv : ∀ i, v i ≠ 0) {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ∃ T : Finset ℝ, ∀ t i u q, u ∈ Icc (0:ℝ) 1 →
      sweptCurve (l i) (r i) (p i) (v i) k (t,u) = c q →
      AmbientIsotopy.strandDeriv (sweptCurve (l i) (r i) (p i) (v i) k) (t,u) = 0 → t ∈ T := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  choose T _ contain using fun i q ↦
    exists_finset_sweptCurve_tangencies (l i) (r i) (p i) (v i) k (c q) (hv i) hk
  exact ⟨Finset.univ.biUnion (fun a : ι × κ ↦ T a.1 a.2),fun t i u q hu h d ↦
    Finset.mem_biUnion.mpr ⟨(i,q),Finset.mem_univ _,contain i q t u hu h d⟩⟩

/-- A single positive half-height separates all regular event levels on a
neighborhood of the sample. Empty and singleton lists require no exceptions. -/
theorem exists_eventually_separated_halfHeight {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (z : ι → X → ℝ) {x : X} (ct : ∀ i, ContinuousAt (z i) x)
    (distinct : Function.Injective fun i ↦ z i x) :
    ∃ η > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → 3*η < |z i y - z j y| := by
  have gap : ∀ᶠ η : ℝ in 𝓝 0, ∀ i j, i ≠ j → 3*η < |z i x-z j x| := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ ne ↦ (ne eq).elim
    have h := abs_pos.mpr (sub_ne_zero.mpr (distinct.ne eq))
    filter_upwards [eventually_lt_nhds (show 0 < |z i x-z j x|/3 by positivity)] with η hη _
    linarith only [hη]
  obtain ⟨η,sep,pos⟩ := ((gap.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨η,pos,eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_⟩
  by_cases eq : i = j
  · exact Eventually.of_forall fun _ ne ↦ (ne eq).elim
  exact (continuousAt_const.eventually_lt ((ct i).sub (ct j)).abs (sep i j eq)).mono fun _ h _ ↦ h

end Turaev94.RibbonGraphs
