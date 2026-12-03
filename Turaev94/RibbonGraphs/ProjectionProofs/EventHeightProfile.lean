/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsIsotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Separate heights at finitely many marked picture points

A smooth height displacement can be chosen constant near each marked point and
supported in any prescribed open neighborhood of the marked set. Multiplying it
by a sufficiently small positive parameter separates the marked heights even
when several of them initially agree.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

/-- A compactly supported smooth plateau in a prescribed open neighborhood of a compact set. -/
theorem exists_smooth_plateau {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (compact : IsCompact K) (op : IsOpen U)
    (inside : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] fun _ ↦ 1 := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between compact op inside
  obtain ⟨M,hM,hKM,hML⟩ := exists_compact_between compact isOpen_interior hKL
  obtain ⟨f,hf,_,support,one⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hM.isClosed hML
  have sub : tsupport f ⊆ L := by
    rw [tsupport,support]
    exact hL.isClosed.closure_subset_iff.mpr interior_subset
  refine ⟨f,hf,hL.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans hLU,?_⟩
  intro x hx
  filter_upwards [isOpen_interior.mem_nhds (hKM hx)] with y hy
  exact (one y).mp (interior_subset hy)

private theorem eventually_injective_shifted_heights {n : ℕ} (z : Fin n → ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Injective fun i ↦ z i + a * (i.val : ℝ) := by
  have pair (i j : Fin n) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), z i + a * i.val = z j + a * j.val → i = j := by
    by_cases h : z i = z j
    · filter_upwards [self_mem_nhdsWithin] with a ha he
      rw [h] at he
      apply Fin.ext
      exact_mod_cast mul_left_cancel₀ (ne_of_gt ha) (add_left_cancel he)
    · have ci (v : Fin n) : Continuous (fun a : ℝ ↦ z v + a * v.val) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have unequal : ∀ᶠ a in 𝓝 (0 : ℝ), z i + a * i.val ≠ z j + a * j.val :=
        (isClosed_eq (ci i) (ci j)).isOpen_compl.mem_nhds (by simpa using h)
      exact (unequal.filter_mono nhdsWithin_le_nhds).mono fun _ hn eq ↦ (hn eq).elim
  exact (eventually_all.mpr fun i ↦ eventually_all.mpr (pair i)).mono fun _ all _ _ ↦ all _ _

/-- Assign distinct heights to the marked points by arbitrarily small vertical
translations. Each translation is constant on a neighborhood of its point. -/
theorem exists_separating_height_profile {n : ℕ} (c : Fin n → ℝ × ℝ) (inj : Injective c)
    {U : Set (ℝ × ℝ)} (op : IsOpen U) (mem : ∀ i, c i ∈ U) :
    ∃ f : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ i, f =ᶠ[𝓝 (c i)] fun _ ↦ (i.val : ℝ)) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), Injective fun i ↦ (c i).2 + a * f (c i) := by
  classical
  let others (i : Fin n) := c '' {j | j ≠ i}
  have closed i : IsClosed (others i) := ((Set.toFinite _).image c).isClosed
  have inside i : {c i} ⊆ U \ others i := by
    rintro x (rfl : x = c i)
    exact ⟨mem i,fun ⟨j,hj,he⟩ ↦ hj (inj he)⟩
  choose b smooth compact sub plateau using fun i ↦ exists_smooth_plateau isCompact_singleton
    (op.sdiff (closed i)) (inside i)
  let f (x : ℝ × ℝ) := ∑ i, (i.val : ℝ) * b i x
  let K := ⋃ i, tsupport (b i)
  have hK : IsCompact K := isCompact_iUnion compact
  have subK : tsupport f ⊆ K := by
    apply hK.isClosed.closure_subset_iff.mpr
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro i _
    rw [image_eq_zero_of_notMem_tsupport (fun hi ↦ hn (mem_iUnion.mpr ⟨i,hi⟩)),mul_zero]
  have flat (i : Fin n) : f =ᶠ[𝓝 (c i)] fun _ ↦ (i.val : ℝ) := by
    have zero (j : Fin n) : ∀ᶠ x in 𝓝 (c i), j ≠ i → b j x = 0 := by
      by_cases eq : j = i
      · exact Eventually.of_forall fun _ hj ↦ (hj eq).elim
      · have hn : c i ∉ tsupport (b j) := fun h ↦ (sub j h).2 ⟨i,Ne.symm eq,rfl⟩
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with x hx _
        exact image_eq_zero_of_notMem_tsupport hx
    filter_upwards [eventually_all.mpr zero,plateau i (c i) (mem_singleton _)] with x hz ho
    change ∑ j, (j.val : ℝ) * b j x = _
    rw [Finset.sum_eq_single i _ (by simp),ho,mul_one]
    intro j _ hj
    rw [hz j hj,mul_zero]
  refine ⟨f,ContDiff.sum (fun i _ ↦ contDiff_const.mul (smooth i)),
    hK.of_isClosed_subset (isClosed_tsupport _) subK,
    subK.trans (iUnion_subset fun i _ hx ↦ (sub i hx).1),flat,?_⟩
  simpa only [fun i ↦ (flat i).self_of_nhds] using eventually_injective_shifted_heights (fun i ↦ (c i).2)

end Turaev94.RibbonGraphs
