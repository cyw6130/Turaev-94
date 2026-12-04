/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutSplitFibers
public import Turaev94.RibbonGraphs.StripReconstruction.CutBands
import Mathlib.Order.Fin.Tuple

/-!
# The pieces between successive visits to a cut

The material parameters of a band, augmented by its two old bases, divide
the closed rectangle into embedded bands. Each open piece belongs to one
half, also at its lateral edges. The closed pieces recover the orientation
and directed boundary of the parent.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

noncomputable section

/-- Consecutive closed intervals cover the interval from the first to the last
mark of a nonempty subdivision. -/
theorem exists_mem_adjacent_Icc {n : ℕ} (hn : 0 < n) (f : Fin (n+1) → ℝ) {t : ℝ}
    (ht : t ∈ Icc (f 0) (f (Fin.last n))) : ∃ j : Fin n, t ∈ Icc (f j.castSucc) (f j.succ) := by
  classical
  let S := Finset.univ.filter (fun j : Fin n ↦ t ≤ f j.succ)
  have mem (j : Fin n) : j ∈ S ↔ t ≤ f j.succ := by simp [S]
  let last : Fin n := ⟨n-1,by omega⟩
  have ends : last.succ = Fin.last n := Fin.ext (by change n-1+1 = n; omega)
  have hit : last ∈ S := (mem _).mpr (ends.symm ▸ ht.2)
  let j := S.min' ⟨_,hit⟩
  refine ⟨j,?_,(mem j).mp (S.min'_mem _)⟩
  by_cases zero : j.val = 0
  · exact (congrArg f (show j.castSucc = 0 from Fin.ext zero)).le.trans ht.1
  · have h0 := j.isLt
    let prev : Fin n := ⟨j.val-1,by omega⟩
    have lt : prev < j := by change j.val-1 < j.val; omega
    have below : prev ∉ S := fun hp ↦ lt.not_ge (S.min'_le prev hp)
    have eq : prev.succ = j.castSucc := Fin.ext (by change j.val-1+1 = j.val; omega)
    exact ((congrArg f eq).symm.le.trans (lt_of_not_ge (mt (mem prev).mpr below)).le)

/-- The open band piece, including its two lateral material edges, lies wholly
on one side of the horizontal cut. -/
theorem StrandWindow.below_or_above_of_avoids {h : ℝ × ℝ → ℝ} {z : ℝ}
    (W : StrandWindow) (ch : Continuous h)
    (avoids : ∀ u ∈ Icc 0 1, ∀ t ∈ Ioo (W.lower u) (W.upper u), h (u,t) ≠ z) :
    (∀ u ∈ Icc 0 1, ∀ t ∈ Ioo (W.lower u) (W.upper u), h (u,t) < z) ∨
    (∀ u ∈ Icc 0 1, ∀ t ∈ Ioo (W.lower u) (W.upper u), z < h (u,t)) := by
  let A := Icc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
  have sections (q : ℝ × ℝ) (hq : q ∈ A) : W.parameter q ∈ Ioo (W.lower q.1) (W.upper q.1) := by
    have pos := sub_pos.mpr (W.ordered q.1 hq.1)
    exact ⟨by dsimp [StrandWindow.parameter]; linarith only [mul_pos hq.2.1 pos],
      by dsimp [StrandWindow.parameter]; linarith only [mul_pos (sub_pos.mpr hq.2.2) pos]⟩
  have cover {u t : ℝ} (hu : u ∈ Icc 0 1) (ht : t ∈ Ioo (W.lower u) (W.upper u)) :
      ∃ q ∈ A, W.bandMap q = (u,t) := by
    let l := W.lower u
    let r := W.upper u
    have pos : 0 < r-l := sub_pos.mpr (W.ordered u hu)
    refine ⟨(u,(t-l)/(r-l)),⟨hu,div_pos (sub_pos.mpr ht.1) pos,(div_lt_one pos).mpr (sub_lt_sub_right ht.2 l)⟩,
      Prod.ext rfl ?_⟩
    change l+(t-l)/(r-l)*(r-l) = t
    rw [div_mul_cancel₀ _ pos.ne']
    ring
  have side := (isPreconnected_Icc.prod isPreconnected_Ioo).mapsTo_Ioi_or_Iio
    (ch.comp (continuous_fst.prodMk W.smooth_parameter.continuous)).continuousOn
    (fun q hq ↦ avoids _ hq.1 _ (sections q hq))
  rcases side with above | below
  · right
    intro u hu t ht
    obtain ⟨q,hq,eq⟩ := cover hu ht
    exact eq ▸ above hq
  · left
    intro u hu t ht
    obtain ⟨q,hq,eq⟩ := cover hu ht
    exact eq ▸ below hq

namespace MaterialCut

variable {h : ℝ × ℝ → ℝ} {z : ℝ} (K : MaterialCut h z)

/-- The cut graphs in longitudinal order with the two original bases adjoined. -/
def boundary : Fin (K.count+2) → ℝ → ℝ :=
  Fin.snoc (Fin.cons (fun _ ↦ 0) K.visit) (fun _ ↦ 1)

theorem boundary_zero : K.boundary 0 = fun _ ↦ 0 := by
  rw [show (0 : Fin (K.count+2)) = (0 : Fin (K.count+1)).castSucc from rfl]
  simp only [boundary,Fin.snoc_castSucc,Fin.cons_zero]

theorem boundary_last : K.boundary (Fin.last (K.count+1)) = fun _ ↦ 1 := Fin.snoc_last ..

theorem boundary_visit (j : Fin K.count) : K.boundary j.succ.castSucc = K.visit j := by
  simp only [boundary,Fin.snoc_castSucc,Fin.cons_succ]

theorem smooth_boundary (j : Fin (K.count+2)) : ContDiff ℝ ∞ (K.boundary j) := by
  cases j using Fin.lastCases with
  | last => rw [boundary_last]; exact contDiff_const
  | cast j =>
    cases j using Fin.cases with
    | zero => rw [show (0 : Fin (K.count+1)).castSucc = 0 from rfl,boundary_zero]; exact contDiff_const
    | succ j => rw [boundary_visit]; exact K.smooth j

theorem strictMono_boundary {u : ℝ} (hu : u ∈ Icc 0 1) :
    StrictMono (fun j ↦ K.boundary j u) := by
  let f : Fin (K.count+1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) (0:ℝ) (fun j ↦ K.visit j u)
  have mono : StrictMono f := Fin.strictMono_cons.mpr ⟨fun j ↦ (K.interior u hu j).1,K.ordered u hu⟩
  have atNode (j : Fin (K.count+1)) : K.boundary j.castSucc u = f j := by
    cases j using Fin.cases with
    | zero => exact congrFun K.boundary_zero u
    | succ j => exact congrFun (K.boundary_visit j) u
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  rw [atNode]
  cases j using Fin.lastCases with
  | last =>
    rw [show (Fin.last K.count).succ = Fin.last (K.count+1) from rfl,K.boundary_last]
    generalize (Fin.last K.count) = k
    cases k using Fin.cases with
    | zero => exact zero_lt_one
    | succ k => exact (K.interior u hu k).2
  | cast j => rw [Fin.succ_castSucc,atNode]; exact mono j.castSucc_lt_succ

/-- The band window with consecutive cut graphs (or old end bases) as endpoints. -/
def window (j : Fin (K.count+1)) : StrandWindow where
  lower := K.boundary j.castSucc
  upper := K.boundary j.succ
  smooth_lower := K.smooth_boundary _
  smooth_upper := K.smooth_boundary _
  ordered _ hu := K.strictMono_boundary hu j.castSucc_lt_succ

theorem window_inside (j : Fin (K.count+1)) (u : ℝ) (hu : u ∈ Icc 0 1) :
    Icc ((K.window j).lower u) ((K.window j).upper u) ⊆ Icc 0 1 := by
  have mono := (K.strictMono_boundary hu).monotone
  exact Icc_subset_Icc ((congrFun K.boundary_zero u).symm.le.trans (mono (Fin.zero_le j.castSucc)))
    ((mono (Fin.le_last j.succ)).trans_eq (congrFun K.boundary_last u))

/-- Each point of the closed material fiber belongs to a closed window. -/
theorem exists_mem_window (u t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ j, t ∈ Icc ((K.window j).lower u) ((K.window j).upper u) :=
  exists_mem_adjacent_Icc (Nat.succ_pos _) (fun k ↦ K.boundary k u)
    ⟨(congrFun K.boundary_zero u).le.trans ht.1,ht.2.trans_eq (congrFun K.boundary_last u).symm⟩

/-- An interior longitudinal parameter between successive visits misses the cut. -/
theorem ne_cut_in_window (j : Fin (K.count+1)) {u t : ℝ} (hu : u ∈ Icc 0 1)
    (ht : t ∈ Ioo ((K.window j).lower u) ((K.window j).upper u)) : h (u,t) ≠ z := by
  intro eq
  obtain ⟨k,hk⟩ := (K.fiber u hu).subset ⟨K.window_inside j u hu (Ioo_subset_Icc_self ht),eq⟩
  have hit := (congrFun (K.boundary_visit k) u).trans hk
  have mono := K.strictMono_boundary hu
  have lo : j.castSucc < k.succ.castSucc := mono.lt_iff_lt.mp (ht.1.trans_eq hit.symm)
  have hi : k.succ.castSucc < j.succ := mono.lt_iff_lt.mp (hit.trans_lt ht.2)
  change j.val < k.val + 1 at lo
  change k.val + 1 < j.val + 1 at hi
  omega

/-- The open band piece, including its two lateral material edges, lies wholly
on one side of the horizontal cut. -/
theorem window_below_or_above (ch : Continuous h) (j : Fin (K.count+1)) :
    let W := K.window j
    (∀ u ∈ Icc 0 1, ∀ t ∈ Ioo (W.lower u) (W.upper u), h (u,t) < z) ∨
    (∀ u ∈ Icc 0 1, ∀ t ∈ Ioo (W.lower u) (W.upper u), z < h (u,t)) :=
  (K.window j).below_or_above_of_avoids ch (fun _ hu _ ht ↦ K.ne_cut_in_window j hu ht)

/-- The material windows reconstruct the oriented parent band and the side
selected by its direction. -/
theorem iUnion_window_bands (B : Band) :
    (⋃ j, ((K.window j).band B (K.window_inside j)).orientedSupport) = B.orientedSupport ∧
    (⋃ j, ((K.window j).band B (K.window_inside j)).directedSide) = B.directedSide :=
  StrandWindow.iUnion_band_pieces K.window B K.window_inside fun u _ t ht ↦ K.exists_mem_window u t ht

end MaterialCut

end

end Turaev94.RibbonGraphs
