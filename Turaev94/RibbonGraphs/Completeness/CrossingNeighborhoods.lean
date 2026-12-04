/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CrossingContinuation
import Mathlib.Topology.DiscreteSubset

/-!
# All crossings on a compact set of parameter pairs

On a compact set where all coincidences at a given time are transverse
and the first branch lies over the second, the crossing set is finite.
For sufficiently close times, every coincidence on the set belongs to a
continuation of one of these crossings. Branches may pass through the
boundary of the chosen parameter set.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {k l : ℕ} (I : AmbientIsotopy) (G : RibbonSurface k l) (r s : G.Strand)

/-- A coincidence of projected moving cores at the given pair of parameters. -/
def projectedCoincidence (t : ℝ) (u : ℝ × ℝ) : Prop :=
  picture (I.movingCore G r (t,u.1)) = picture (I.movingCore G s (t,u.2))

private theorem continuous_point (r : G.Strand) (param : (ℝ × ℝ) → ℝ) (h : Continuous param) :
    Continuous (fun x : ℝ × (ℝ × ℝ) ↦ picture (I.movingCore G r (x.1,param x.2))) := by
  have hc := (I.contDiff_movingCore G r).continuous.comp (continuous_fst.prodMk (h.comp continuous_snd))
  exact hc.fst.prodMk hc.snd.snd

private theorem isClosed_coincidences :
    IsClosed {x : ℝ × (ℝ × ℝ) | I.projectedCoincidence G r s x.1 x.2} :=
  isClosed_eq (I.continuous_point G r Prod.fst continuous_fst)
    (I.continuous_point G s Prod.snd continuous_snd)

private theorem uniform_on_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {U : Set (ℝ × (ℝ × ℝ))} {τ : ℝ} (hU : ∀ p ∈ K, U ∈ 𝓝 (τ,p)) :
    ∀ᶠ t in 𝓝 τ, ∀ p ∈ K, (t,p) ∈ U := by
  obtain ⟨V,W,hV,_,hτ,hW,sub⟩ := generalized_tube_lemma (isCompact_singleton (x := τ)) hK
    isOpen_interior (s := {τ}) (n := interior U) (by
      rintro ⟨t,p⟩ ⟨rfl : t = τ,hp⟩
      exact mem_interior_iff_mem_nhds.mpr (hU p hp))
  filter_upwards [hV.mem_nhds (hτ (mem_singleton _))] with t ht p hp
  exact interior_subset (sub ⟨ht,hW hp⟩)

/-- All crossings in the compact region are locally accounted for by a single
finite family. The parameters run over the smooth extensions of the charts. -/
theorem exists_finite_crossing_branches (τ : ℝ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (depth : ∀ u ∈ K, I.projectedCoincidence G r s τ u →
      (I.movingCore G r (τ,u.1)).2.1 < (I.movingCore G s (τ,u.2)).2.1)
    (transverse : ∀ u ∈ K, I.projectedCoincidence G r s τ u →
      pictureArea (deriv (fun z ↦ picture (I.movingCore G r (τ,z))) u.1)
        (deriv (fun z ↦ picture (I.movingCore G s (τ,z))) u.2) ≠ 0) :
    ∃ (S : Finset (ℝ × ℝ)) (w : (ℝ × ℝ) → ℝ → ℝ × ℝ),
      (∀ p, p ∈ S ↔ p ∈ K ∧ I.projectedCoincidence G r s τ p) ∧
      (∀ p ∈ S, w p τ = p ∧ ContDiffAt ℝ ∞ (w p) τ) ∧
      ∀ᶠ t in 𝓝 τ,
        (∀ p ∈ S, I.projectedCoincidence G r s t (w p t) ∧
          (I.movingCore G r (t,(w p t).1)).2.1 < (I.movingCore G s (t,(w p t).2)).2.1) ∧
        ∀ p ∈ K, I.projectedCoincidence G r s t p ↔ ∃ u ∈ S, w u t = p := by
  classical
  let A := {p | p ∈ K ∧ I.projectedCoincidence G r s τ p}
  have closed := I.isClosed_coincidences G r s
  have compact : IsCompact A := hK.inter_right
    (closed.preimage ((continuous_const (y := τ)).prodMk continuous_id))
  have localBranch (p : A) := I.exists_crossing_branch G r s τ p.val p.property.2
    (depth _ p.property.1 p.property.2) (transverse _ p.property.1 p.property.2)
  choose branch init smooth stays unique using localBranch
  have finite : A.Finite := compact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr (by
    intro p hp
    have lift : ContinuousAt (fun u : ℝ × ℝ ↦ (τ,u)) p := (continuous_const.prodMk continuous_id : Continuous (fun u : ℝ × ℝ ↦ (τ,u))).continuousAt
    have h := lift (unique ⟨p,hp⟩)
    obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp h
    refine ⟨V,op,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem,hp⟩)⟩
    rintro q ⟨hq,hin⟩
    change q = p
    exact ((sub hq).mp hin.2).symm.trans (init ⟨p,hp⟩)))
  let S := finite.toFinset
  let w (p : ℝ × ℝ) := if h : p ∈ A then branch ⟨p,h⟩ else fun _ ↦ p
  have memS (p) : p ∈ S ↔ p ∈ A := finite.mem_toFinset
  have eqw (p : A) : w p.val = branch p := dite_eq_left p.property
  let U := {x : ℝ × (ℝ × ℝ) | I.projectedCoincidence G r s x.1 x.2 →
    ∃ u ∈ S, w u x.1 = x.2}
  have near : ∀ p ∈ K, U ∈ 𝓝 (τ,p) := by
    intro p hp
    by_cases he : I.projectedCoincidence G r s τ p
    · let j : A := ⟨p,hp,he⟩
      filter_upwards [unique j] with x hx
      exact fun hc ↦ ⟨p,(memS _).mpr j.property,(eqw j ▸ (hx.mp hc))⟩
    · filter_upwards [closed.isOpen_compl.mem_nhds he] with x hx
      exact fun hc ↦ (hx hc).elim
  have simultaneous : ∀ᶠ t in 𝓝 τ, ∀ p ∈ S, I.projectedCoincidence G r s t (w p t) ∧
      (I.movingCore G r (t,(w p t).1)).2.1 < (I.movingCore G s (t,(w p t).2)).2.1 := by
    apply (eventually_all_finset S).mpr
    intro p hp
    let j : A := ⟨p,(memS _).mp hp⟩
    change ∀ᶠ t in 𝓝 τ, I.projectedCoincidence G r s t (w j.val t) ∧ _
    rw [show w p = branch j from eqw j]
    exact stays j
  refine ⟨S,w,memS,?_,?_⟩
  · intro p hp
    let j : A := ⟨p,(memS _).mp hp⟩
    exact ⟨(eqw j) ▸ init j,(eqw j) ▸ smooth j⟩
  · filter_upwards [uniform_on_compact hK near,simultaneous] with t h ht
    refine ⟨ht,fun p hp ↦ ⟨h p hp,?_⟩⟩
    rintro ⟨u,hu,rfl⟩
    exact (ht u hu).1

end

end Turaev94.RibbonGraphs.AmbientIsotopy
