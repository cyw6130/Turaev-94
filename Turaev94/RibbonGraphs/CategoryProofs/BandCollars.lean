/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Tactic.Linarith

/-!
# Product collars on the incident bands

The collar axiom describes the union of all pieces. Over a single free
slot, compactness separates every other piece from its boundary interval.
This identifies the whole rectangle over the slot with its incident band,
on a possibly shorter collar.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set

/-- The number of free slots on the indicated boundary plane. -/
def Base.slots (e : Base) (k l : ℕ) : ℕ := match e with
  | .bottom => k
  | .top => l

/-- The free port at a specified boundary slot. -/
def Base.freePort (e : Base) {k l c : ℕ} {ar : Fin c → Base → ℕ}
    (i : Fin (e.slots k l)) : Port k l c ar :=
  match e with
  | .bottom => .input i
  | .top => .output i

namespace RibbonSurface

variable (G : RibbonSurface k l)

/-- The band and its base attached to a given free boundary interval. -/
def freeEnd (e : Base) (i : Fin (e.slots k l)) : Fin G.bands × Base :=
  G.ends.symm (e.freePort i)

theorem base_freeEnd (e : Base) (i : Fin (e.slots k l)) :
    (G.band (G.freeEnd e i).1).base (G.freeEnd e i).2 = standardInterval i e.coordinate := by
  rw [G.base_eq, freeEnd, Prod.mk.eta, Equiv.apply_symm_apply]
  cases e <;> rfl

private def otherPieces (b : Fin G.bands) : Set Space :=
  (⋃ i : {i : Fin G.bands // i ≠ b}, (G.band i.val).support) ∪
    (⋃ a, (G.annulus a).support) ∪ (⋃ q, (G.coupon q).support)

private theorem compact_otherPieces (b : Fin G.bands) : IsCompact (otherPieces G b) :=
  ((isCompact_iUnion fun i : {i : Fin G.bands // i ≠ b} ↦ (G.band i.val).isCompact_support).union
    (isCompact_iUnion fun a ↦ (G.annulus a).isCompact_support)).union
    (isCompact_iUnion fun q ↦ (G.coupon q).isCompact_support)

private theorem support_subset_band_union (b : Fin G.bands) :
    G.support ⊆ (G.band b).support ∪ otherPieces G b := by
  rintro p ((h | h) | h)
  · obtain ⟨i,hp⟩ := mem_iUnion.mp h
    by_cases he : i = b
    · exact Or.inl (he ▸ hp)
    · exact Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨i,he⟩,hp⟩)))
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr h)

private theorem free_base_disjoint (e : Base) (i : Fin (e.slots k l)) :
    Disjoint (standardInterval i e.coordinate) (otherPieces G (G.freeEnd e i).1) := by
  rw [disjoint_left]
  rintro p hp ((h | h) | h)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hb := (G.band _).base_subset_support _ ((G.base_freeEnd e i).symm ▸ hp)
    exact disjoint_left.mp (G.disjoint_bands j.property) hj hb
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h
    have hz := G.annulus_interior a ha
    have he := hp.2.2
    cases e <;> simp_all [Base.coordinate, mem_Ioo]
  · obtain ⟨q,hq⟩ := mem_iUnion.mp h
    have hz := G.coupon_interior q hq
    have he := hp.2.2
    cases e <;> simp_all [Base.coordinate, mem_Ioo]

theorem exists_collar_at_plane (e : Base) :
    ∃ d > 0, ∀ p : Space, p.2.2 ∈ Icc 0 1 → |p.2.2 - e.coordinate| ≤ d →
      (p ∈ G.support ↔ ∃ i : Fin (e.slots k l), p ∈ standardInterval i p.2.2) := by
  obtain ⟨d, hd, _, lo, hi⟩ := G.collars
  refine ⟨d, hd, ?_⟩
  cases e with
  | bottom =>
    intro p hz h
    rw [Base.coordinate, sub_zero, abs_of_nonneg hz.1] at h
    exact lo p ⟨hz.1,h⟩
  | top =>
    intro p hz h
    rw [Base.coordinate, abs_of_nonpos (sub_nonpos.mpr hz.2)] at h
    exact hi p ⟨by linarith,hz.2⟩

/-- Sufficiently close to a free boundary interval, its entire vertical rectangle
belongs to its incident band. No other piece meets this rectangle. -/
theorem exists_freeEnd_collar (e : Base) (i : Fin (e.slots k l)) :
    ∃ δ > 0, ∀ p : Space, p.2.2 ∈ Icc 0 1 → |p.2.2 - e.coordinate| ≤ δ →
      p ∈ standardInterval i p.2.2 →
      p ∈ (G.band (G.freeEnd e i).1).support ∧
      (∀ j : Fin G.bands, p ∈ (G.band j).support → j = (G.freeEnd e i).1) ∧
      (∀ a, p ∉ (G.annulus a).support) ∧ ∀ q, p ∉ (G.coupon q).support := by
  let b := (G.freeEnd e i).1
  let X : Set Space := {p | p.1 ∈ Icc ((i.val : ℝ) + 1 - 1/10) (i.val + 1 + 1/10) ∧ p.2.1 = 0}
  have hX : IsClosed X :=
    (isClosed_Icc.preimage continuous_fst).inter (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
  let K := otherPieces G b ∩ X
  have hK : IsCompact K := (compact_otherPieces G b).inter_right hX
  let f (p : Space) := |p.2.2 - e.coordinate|
  have hf : Continuous f := ((continuous_snd.comp continuous_snd).sub continuous_const).abs
  have positive (p : Space) (hp : p ∈ K) : 0 < f p := by
    apply abs_pos.mpr
    intro h
    exact disjoint_left.mp (free_base_disjoint G e i) ⟨hp.2.1,hp.2.2,sub_eq_zero.mp h⟩ hp.1
  obtain ⟨d,hd,hgap⟩ := hK.exists_forall_le' hf.continuousOn positive
  obtain ⟨d',hd',hd'd⟩ := exists_between hd
  obtain ⟨a,ha,collar⟩ := exists_collar_at_plane G e
  refine ⟨min d' a, lt_min hd' ha, ?_⟩
  intro p hz hp hi
  have hs := (collar p hz (hp.trans (min_le_right ..))).2 ⟨i,hi⟩
  have hn : p ∉ otherPieces G b := fun h ↦
    (hd'd.trans_le (hgap p ⟨h,hi.1,hi.2.1⟩)).not_ge (hp.trans (min_le_left ..))
  have hb := (support_subset_band_union G b hs).resolve_right hn
  refine ⟨hb, fun j hj ↦ ?_, fun a h ↦ hn (.inl (.inr (mem_iUnion.mpr ⟨a,h⟩))),
    fun q h ↦ hn (.inr (mem_iUnion.mpr ⟨q,h⟩))⟩
  by_contra h
  exact disjoint_left.mp (G.disjoint_bands h) hj hb

end RibbonSurface

end Turaev94.RibbonGraphs
