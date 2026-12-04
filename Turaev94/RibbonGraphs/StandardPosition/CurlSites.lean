/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CoreRepresentative
public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseCrossings
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactness.Lindelof

/-!
# Isolated regular sites for framing curls

Transverse coincidences are isolated in the product of two parameter lines,
so their projections there are countable. On every strand choose a height-
regular interior parameter which projects alone, off every coupon rectangle.
Compactness separates the rest of the curves from any small parameter arc
about that site, including the two lifts of an annular seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter Function
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem countable_transverse_parameters (i j : G.Strand) :
    {p : ℝ × ℝ | G.projectedCore i p.1 = G.projectedCore j p.2 ∧
      pictureArea (deriv (G.projectedCore i) p.1) (deriv (G.projectedCore j) p.2) ≠ 0}.Countable := by
  apply IsLindelof.countable (HereditarilyLindelofSpace.isLindelof _)
  apply isDiscrete_iff_discreteTopology.mp
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro ⟨u,v⟩ ⟨eq,trans⟩
  have ev := eventually_eq_of_transverse (G.contDiff_projectedCore i) (G.contDiff_projectedCore j) eq trans
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp ev
  exact ⟨U,op,Subset.antisymm (fun p h ↦ sub h.1 h.2.1) (singleton_subset_iff.mpr ⟨mem,eq,trans⟩)⟩

/-- Each strand contains a crossing-free and height-regular interior site,
separated from the projected coupon rectangles. Its location has a unique
lift on the closed fundamental squares. -/
theorem exists_regular_curl_site (F : Fin G.coupons → CouponFrame)
    (contacts : ∀ p q, G.location p ∈ (F q).rectangle ↔ G.AttachedAt p q)
    (critical : {p : G.CorePoint | (G.tangent p).2 = 0}.Finite)
    (trans : ∀ p q, G.Overcrossing p q → pictureArea (G.tangent p) (G.tangent q) ≠ 0)
    (i : G.Strand) :
    ∃ u ∈ Ioo (0 : ℝ) 1, (deriv (G.projectedCore i) u).2 ≠ 0 ∧
      (∀ q, G.projectedCore i u ∉ (F q).rectangle) ∧
      ∀ j v, v ∈ Icc (0 : ℝ) 1 → G.projectedCore j v = G.projectedCore i u → j = i ∧ v = u := by
  let E := (fun p : G.CorePoint ↦ p.2.val) '' {p | (G.tangent p).2 = 0}
  let Z j := {w : ℝ × ℝ | G.projectedCore i w.1 = G.projectedCore j w.2 ∧
    pictureArea (deriv (G.projectedCore i) w.1) (deriv (G.projectedCore j) w.2) ≠ 0}
  let X := E ∪ ⋃ j, Prod.fst '' Z j
  have count : X.Countable := (critical.countable.image _).union (countable_iUnion fun j ↦
    (G.countable_transverse_parameters i j).image _)
  obtain ⟨u,hu,out⟩ : ∃ u ∈ Ioo (0 : ℝ) 1, u ∉ X := by
    by_contra! h
    exact zero_lt_one.not_ge (Cardinal.Real.Ioo_countable_iff.mp (count.mono (fun t ht ↦ h t ht)))
  have dom : u ∈ G.coreDomain i := by cases i <;> exact ⟨hu.1.le,by first | exact hu.2 | exact hu.2.le⟩
  let p : G.CorePoint := ⟨i,u,dom⟩
  refine ⟨u,hu,fun hz ↦ out (.inl ⟨p,hz,rfl⟩),?_,?_⟩
  · intro q hit
    have attached := (contacts p q).mp hit
    cases i with
    | inr => exact attached.elim
    | inl b =>
      obtain ⟨e,_,_,h,_⟩ := attached
      cases e with
      | bottom => exact hu.1.ne' h
      | top => exact hu.2.ne h
  · intro j v hv same
    have ok := G.admissibleParameter_of_mem_Icc j hv
    let q := G.corePointAt j v ok
    have eq : G.location p = G.location q := same.symm.trans (G.location_corePointAt j v ok).symm
    by_cases he : p = q
    · have ij : i = j := congrArg Sigma.fst he
      subst j
      have param := congrArg (fun w : G.CorePoint ↦ w.2.val) he
      cases i with
      | inl b => exact ⟨rfl,param.symm⟩
      | inr j =>
        change u = toIcoMod zero_lt_one 0 v at param
        rcases hv.2.lt_or_eq with lt|rfl
        · rw [(toIcoMod_eq_self _).mpr (by simpa using (show v ∈ Ico (0 : ℝ) 1 from ⟨hv.1,lt⟩))] at param
          exact ⟨rfl,param.symm⟩
        · have z : toIcoMod zero_lt_one 0 (1 : ℝ) = 0 := by simpa using toIcoMod_apply_right (show (0 : ℝ) < 1 from zero_lt_one) 0
          exact (hu.1.ne' (param.trans z)).elim
    · have area : pictureArea (G.tangent p) (G.tangent q) ≠ 0 := by
        rcases lt_or_gt_of_ne (G.depthCoord_ne_of_location_eq he eq) with lo|hi
        · exact trans p q ⟨eq,lo⟩
        · intro zero
          apply trans q p ⟨eq.symm,hi⟩
          dsimp [pictureArea] at zero ⊢
          linear_combination -zero
      rw [show G.tangent q = deriv (G.projectedCore j) v from G.tangent_corePointAt j v ok] at area
      exact (out (.inr (mem_iUnion.mpr ⟨j,⟨(u,v),⟨same.symm,area⟩,rfl⟩⟩))).elim

/-- For a site with a unique lift, every branch meeting a sufficiently small
picture neighborhood lies in the prescribed parameter neighborhood on that
strand. -/
theorem eventually_parameters_at_site {i : G.Strand} {u : ℝ} {B : Set ℝ} (nb : B ∈ 𝓝 u)
    (uniq : ∀ j v, v ∈ Icc (0 : ℝ) 1 → G.projectedCore j v = G.projectedCore i u → j = i ∧ v = u) :
    ∀ᶠ y in 𝓝 (G.projectedCore i u), ∀ j v, v ∈ Icc (0 : ℝ) 1 →
      G.projectedCore j v = y → j = i ∧ v ∈ B := by
  apply eventually_all.mpr
  intro j
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro v hv
  by_cases same : G.projectedCore j v = G.projectedCore i u
  · obtain ⟨ij,rfl⟩ := uniq j v hv same
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds nb] with p hp _
    exact ⟨ij,hp⟩
  · filter_upwards [(isOpen_ne_fun ((G.contDiff_projectedCore j).continuous.comp continuous_snd) continuous_fst).mem_nhds same]
      with p hp he
    exact (hp he).elim

end Turaev94.RibbonGraphs.RibbonSurface
