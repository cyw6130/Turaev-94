/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutSplitWindows
import Turaev94.RibbonGraphs.StripReconstruction.CutComponents

/-!
# Opening every annular arc at the horizontal cut

Start at the first visit in a turn based at a regular angular origin. Append
its translate by one to the list of visits. This gives a window through the
angular seam, with the same direction and orientation as every other arc.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.MaterialCut

open Set Function CategoryTheory
open scoped ContDiff

noncomputable section

variable {A : Annulus} {θ z : ℝ} (K : MaterialCut (fun q ↦ (A.param (θ+q.2,q.1)).2.2) z)
  (hk : 0 < K.count)

private theorem lift_cut_visit {u t : ℝ} (hu : u ∈ Icc 0 1) (hit : (A.param (t,u)).2.2 = z) :
    ∃ k : Fin K.count, toIcoMod zero_lt_one θ t = θ+K.visit k u := by
  let w := toIcoMod zero_lt_one θ t
  have dom := toIcoMod_mem_Ico zero_lt_one θ t
  have same : A.param (w,u) = A.param (t,u) := (A.periodic u hu).sub_zsmul_eq _
  have mem : w-θ ∈ Icc 0 1 := ⟨sub_nonneg.mpr dom.1,by linarith only [dom.2]⟩
  obtain ⟨j,eq⟩ := (K.fiber u hu).subset ⟨mem,by
    change (A.param (θ+(w-θ),u)).2.2 = z
    rw [add_sub_cancel,same,hit]⟩
  exact ⟨j,by change w = θ+K.visit j u; linarith only [eq]⟩

/-- A visit-free annulus lies wholly in one open half-slab. -/
theorem annulus_below_or_above_of_count_zero (empty : K.count = 0) :
    (∀ p ∈ A.support, p.2.2 < z) ∨ (∀ p ∈ A.support, z < p.2.2) := by
  apply A.toSmoothPatch.below_or_above_of_avoids_plane
  rintro _ ⟨⟨t,u⟩,dom,rfl⟩ hit
  obtain ⟨k,_⟩ := K.lift_cut_visit dom.2 hit
  have := k.isLt
  omega

/-- At a regular internal cut a visited annulus has at least two visits in a turn. -/
theorem two_le_count_of_annulus_cut {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
    {D : StandardProjection G} (d : D.SlicedProjection) (i : d.CutIndex) (a : Fin G.surface.annuli)
    (K : MaterialCut (fun q : ℝ × ℝ ↦ ((G.surface.annulus a).param (θ+q.2,q.1)).2.2) (d.cutHeight i))
    (nonempty : 0 < K.count) : 2 ≤ K.count := by
  let j : Fin K.count := ⟨0,nonempty⟩
  let u : ℝ := 1/2
  let start := θ+K.visit j u
  have hu : u ∈ Icc (0:ℝ) 1 := by dsimp [u]; norm_num
  have dom := K.interior u hu j
  have hit := ((K.fiber u hu).symm ▸ mem_range_self (f := fun k ↦ K.visit k u) j).2
  obtain ⟨v,hv,atCut,_⟩ := d.exists_next_annular_cut i a start hit
  obtain ⟨k,eq⟩ := K.lift_cut_visit hu (t := v) atCut
  by_contra! one
  have same : k = j := Fin.ext (by have := k.isLt; change k.val = 0; omega)
  rw [same] at eq
  have reduced : toIcoMod zero_lt_one θ start = start :=
    (toIcoMod_eq_self _).mpr ⟨le_add_of_nonneg_right dom.1.le,add_lt_add_right dom.2 θ⟩
  have coincide : toIcoMod zero_lt_one start v = toIcoMod zero_lt_one start start :=
    (toIcoMod_eq_toIcoMod _).mpr ((toIcoMod_eq_toIcoMod _).mp (eq.trans reduced.symm))
  rw [(toIcoMod_eq_self _).mpr ⟨hv.1.le,hv.2⟩,toIcoMod_apply_left] at coincide
  exact hv.1.ne coincide.symm

/-- Lifted angular endpoints, with the first endpoint repeated one turn later. -/
def angle : Fin (K.count+1) → ℝ → ℝ :=
  Fin.snoc (fun j u ↦ θ+K.visit j u) (fun u ↦ θ+K.visit ⟨0,hk⟩ u+1)

theorem angle_visit (j : Fin K.count) (u : ℝ) : K.angle hk j.castSucc u = θ+K.visit j u := by simp only [angle,Fin.snoc_castSucc]

theorem angle_last (u : ℝ) : K.angle hk (Fin.last K.count) u = θ+K.visit ⟨0,hk⟩ u+1 := by simp only [angle,Fin.snoc_last]

theorem angle_first (u : ℝ) : K.angle hk 0 u = θ+K.visit ⟨0,hk⟩ u :=
  K.angle_visit hk ⟨0,hk⟩ u

theorem smooth_angle (k : Fin (K.count+1)) : ContDiff ℝ ∞ (K.angle hk k) := by
  cases k using Fin.lastCases with
  | last => simpa only [angle,Fin.snoc_last] using
      (contDiff_const (c := θ) |>.add (K.smooth ⟨0,hk⟩)).add (contDiff_const (c := (1:ℝ)))
  | cast j => simpa only [angle,Fin.snoc_castSucc] using contDiff_const.add (K.smooth j)

theorem strictMono_angle {u : ℝ} (hu : u ∈ Icc 0 1) : StrictMono (fun j ↦ K.angle hk j u) := by
  intro j k lt
  change K.angle hk j u < K.angle hk k u
  cases k using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact (lt_irrefl _ lt).elim
    | cast j =>
      rw [angle_visit,angle_last]
      linarith only [(K.interior u hu j).2,(K.interior u hu ⟨0,hk⟩).1]
  | cast k =>
    cases j using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) lt).elim
    | cast j => rw [angle_visit,angle_visit]; exact add_lt_add_right (K.ordered u hu (Fin.castSucc_lt_castSucc_iff.mp lt)) θ

/-- The arc from one cut visit to its successor in positive angular order. -/
def annularWindow (j : Fin K.count) : StrandWindow where
  lower := K.angle hk j.castSucc
  upper := K.angle hk j.succ
  smooth_lower := K.smooth_angle hk _
  smooth_upper := K.smooth_angle hk _
  ordered _ hu := K.strictMono_angle hk hu j.castSucc_lt_succ

theorem annularWindow_short (two : 2 ≤ K.count) (j : Fin K.count) (u : ℝ) (hu : u ∈ Icc 0 1) :
    (K.annularWindow hk j).upper u - (K.annularWindow hk j).lower u < 1 := by
  have mono := K.strictMono_angle hk hu
  have span : K.angle hk (Fin.last K.count) u = K.angle hk 0 u+1 := by rw [angle_last,angle_first]
  change K.angle hk j.succ u - K.angle hk j.castSucc u < 1
  rcases (Fin.zero_le j.castSucc).eq_or_lt with eq | lt
  · have jzero := congrArg Fin.val eq
    have before : j.succ < Fin.last K.count := by
      change 0 = j.val at jzero
      change j.val+1 < K.count
      omega
    linarith only [mono before,span,congrArg (fun k ↦ K.angle hk k u) eq]
  · linarith only [mono lt,mono.monotone (Fin.le_last j.succ),span]

/-- Each angular material fiber is covered modulo one, with the original
parametrization allowed to start anywhere in the turn. -/
theorem exists_mem_annularWindow (u t : ℝ) :
    ∃ j, ∃ a ∈ Icc ((K.annularWindow hk j).lower u) ((K.annularWindow hk j).upper u),
      toIcoMod zero_lt_one 0 a = toIcoMod zero_lt_one 0 t := by
  let start := K.angle hk 0 u
  let a := toIcoMod zero_lt_one start t
  have dom := toIcoMod_mem_Ico zero_lt_one start t
  have last : start+1 = K.angle hk (Fin.last K.count) u := by dsimp only [start]; rw [angle_first,angle_last]
  obtain ⟨j,hj⟩ := exists_mem_adjacent_Icc hk (fun k ↦ K.angle hk k u) ⟨dom.1,dom.2.le.trans_eq last⟩
  exact ⟨j,a,hj,toIcoMod_toIcoMod ..⟩

theorem ne_cut_in_annularWindow (j : Fin K.count) {u t : ℝ} (hu : u ∈ Icc 0 1)
    (ht : t ∈ Ioo ((K.annularWindow hk j).lower u) ((K.annularWindow hk j).upper u)) :
    (A.param (t,u)).2.2 ≠ z := by
  intro hit
  have mono := K.strictMono_angle hk hu
  have lo := (mono.monotone (Fin.zero_le j.castSucc)).trans_lt ht.1
  have hi := ht.2.trans_le (mono.monotone (Fin.le_last j.succ))
  rw [angle_first] at lo
  rw [angle_last] at hi
  have bounds := K.interior u hu ⟨0,hk⟩
  have locate {x : ℝ} (hx : x ∈ Icc θ (θ+1)) (he : (A.param (x,u)).2.2 = z) :
      ∃ k : Fin K.count, θ+K.visit k u = x := by
    have dom : x-θ ∈ Icc 0 1 := ⟨sub_nonneg.mpr hx.1,by linarith only [hx.2]⟩
    obtain ⟨k,hk'⟩ := (K.fiber u hu).subset ⟨dom,by simpa only [add_sub_cancel] using he⟩
    exact ⟨k,by linarith only [hk']⟩
  rcases le_or_gt t (θ+1) with same | wrap
  · obtain ⟨k,atVisit⟩ := locate ⟨by linarith only [lo,bounds.1],same⟩ hit
    have eq := (K.angle_visit hk k u).trans atVisit
    have lower := mono.lt_iff_lt.mp (ht.1.trans_eq eq.symm)
    have upper := mono.lt_iff_lt.mp (eq.trans_lt ht.2)
    change j.val < k.val at lower
    change k.val < j.val+1 at upper
    omega
  · have eq := (A.periodic u hu).sub_eq t
    obtain ⟨k,atVisit⟩ := locate (x := t-1)
      ⟨by linarith only [wrap],by linarith only [hi,bounds.2]⟩
      ((congrArg (fun y : Space ↦ y.2.2) eq).trans hit)
    have first := (K.ordered u hu).monotone (show (⟨0,hk⟩ : Fin K.count) ≤ k from Nat.zero_le _)
    linarith only [hi,atVisit,first]

theorem annularWindow_below_or_above (j : Fin K.count) :
    let W := K.annularWindow hk j
    (∀ u ∈ Icc 0 1, ∀ t ∈ Ioo (W.lower u) (W.upper u), (A.param (t,u)).2.2 < z) ∨
    (∀ u ∈ Icc 0 1, ∀ t ∈ Ioo (W.lower u) (W.upper u), z < (A.param (t,u)).2.2) :=
  (K.annularWindow hk j).below_or_above_of_avoids (h := fun q ↦ (A.param q.swap).2.2)
    (A.smooth.continuous.snd.snd.comp continuous_swap) (fun _ hu _ ht ↦ K.ne_cut_in_annularWindow hk j hu ht)

/-- Rejoining the actual opened annular bands recovers both distinguished
geometric sets of the parent annulus, including its directed boundary circle. -/
theorem iUnion_annularWindow_bands (two : 2 ≤ K.count) :
    (⋃ j, ((K.annularWindow hk j).annulusBand A (K.annularWindow_short hk two j)).orientedSupport) =
      A.orientedSupport ∧
    (⋃ j, ((K.annularWindow hk j).annulusBand A (K.annularWindow_short hk two j)).directedSide) =
      A.directedBoundary :=
  StrandWindow.iUnion_annulus_pieces (K.annularWindow hk) A (K.annularWindow_short hk two)
    fun u _ t _ ↦ K.exists_mem_annularWindow hk u t

end

end Turaev94.RibbonGraphs.MaterialCut
