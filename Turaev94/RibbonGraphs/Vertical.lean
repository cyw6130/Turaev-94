/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Vertical ribbons

The identity presentations of Turaev I.2.3 consist of vertical product rectangles over the
standard boundary intervals of I.(2.1.a–b). Each rectangle may independently point up or down.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

noncomputable section

def verticalLinear : (ℝ × ℝ) →L[ℝ] Space :=
  ((1 / 5 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))

def rectangleParam {n : ℕ} (i : Fin n) (p : ℝ × ℝ) : Space :=
  ((i.val : ℝ) + 1 - 1 / 10, 0, 0) + verticalLinear p

theorem rectangleParam_apply {n : ℕ} (i : Fin n) (s t : ℝ) :
    rectangleParam i (s, t) = ((i.val : ℝ) + 1 - 1 / 10 + s / 5, 0, t) := by
  change ((i.val : ℝ) + 1 - 1 / 10 + (1 / 5) * s, 0 + 0, 0 + t) = _
  rw [zero_add, zero_add, div_mul_eq_mul_div, one_mul]

theorem rectangleParam_fderiv {n : ℕ} (i : Fin n) (p : ℝ × ℝ) :
    fderiv ℝ (rectangleParam i) p = verticalLinear :=
  (verticalLinear.hasFDerivAt.const_add _).fderiv

/-- The vertical band over the `i`th boundary interval, pointing away from `start`. -/
def verticalBand {n : ℕ} (i : Fin n) (start : Base) : Band where
  param := rectangleParam i
  smooth := contDiff_const.add verticalLinear.contDiff
  immersion p _ := by
    rw [rectangleParam_fderiv]
    intro a b h
    have hs := congrArg Prod.fst h
    have ht := congrArg (fun v : Space ↦ v.2.2) h
    change (1 / 5 : ℝ) * a.1 = 1 / 5 * b.1 at hs
    exact Prod.ext (by linarith) ht
  embedding := by
    rintro ⟨s,t⟩ _ ⟨s',t'⟩ _ h
    simp only [rectangleParam_apply, Prod.mk.injEq] at h
    exact Prod.ext (by linarith [h.1]) h.2.2
  start := start

theorem verticalBand_base {n : ℕ} (i : Fin n) (start e : Base) :
    (verticalBand i start).base e = standardInterval i e.coordinate := by
  ext ⟨x,y,z⟩
  change (∃ s ∈ Icc (0 : ℝ) 1, rectangleParam i (s,e.coordinate) = (x,y,z)) ↔ _
  simp only [rectangleParam_apply, Prod.mk.injEq, standardInterval, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨s, ⟨hs, hs'⟩, h, rfl, rfl⟩
    exact ⟨⟨by linarith, by linarith⟩, rfl, rfl⟩
  · rintro ⟨⟨hx, hx'⟩, rfl, rfl⟩
    exact ⟨5 * (x - ((i.val : ℝ) + 1 - 1 / 10)), ⟨by linarith, by linarith⟩,
      by linarith, rfl, rfl⟩

theorem mem_verticalBand_iff {n : ℕ} (i : Fin n) (start : Base) (p : Space) :
    p ∈ (verticalBand i start).support ↔ p ∈ standardInterval i p.2.2 ∧ p.2.2 ∈ Icc 0 1 := by
  rcases p with ⟨x,y,z⟩
  change (∃ a ∈ unitSquare, rectangleParam i a = (x,y,z)) ↔ _
  simp only [unitSquare, Set.mem_prod, standardInterval, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨s,t⟩, ⟨⟨hs, hs'⟩, ht⟩, h⟩
    simp only [rectangleParam_apply, Prod.mk.injEq] at h
    obtain ⟨h, rfl, rfl⟩ := h
    exact ⟨⟨⟨by linarith, by linarith⟩, rfl, trivial⟩, ht⟩
  · rintro ⟨⟨⟨hx, hx'⟩, rfl, _⟩, hz⟩
    refine ⟨(5 * (x - ((i.val : ℝ) + 1 - 1 / 10)),z), ⟨⟨by linarith, by linarith⟩, hz⟩, ?_⟩
    rw [rectangleParam_apply]
    congr 2
    linarith

def verticalPieces {n : ℕ} (dir : Fin n → Base) : RibbonPieces where
  bands := n
  annuli := 0
  coupons := 0
  band i := verticalBand i (dir i)
  annulus := Fin.elim0
  coupon := Fin.elim0

theorem mem_verticalPieces {n : ℕ} (dir : Fin n → Base) (p : Space) :
    p ∈ (verticalPieces dir).support ↔
      (∃ i : Fin n, p ∈ standardInterval i p.2.2) ∧ p.2.2 ∈ Icc 0 1 := by
  simp only [RibbonPieces.support, verticalPieces, mem_union, mem_iUnion, IsEmpty.exists_iff,
    or_false, mem_verticalBand_iff, exists_and_right]

def verticalEnds (n : ℕ) : Fin n × Base ≃ Port n n 0 (fun q ↦ q.elim0) where
  toFun
    | (i, .bottom) => .input i
    | (i, .top) => .output i
  invFun
    | .input i => (i, .bottom)
    | .output i => (i, .top)
    | .coupon q _ _ => q.elim0
  left_inv := by rintro ⟨i, _|_⟩ <;> rfl
  right_inv := by rintro (i|i|q) <;> first | rfl | exact q.elim0

theorem standardInterval_disjoint {n : ℕ} {i j : Fin n} (h : i ≠ j) (z : ℝ) :
    Disjoint (standardInterval i z) (standardInterval j z) := by
  rw [Set.disjoint_left]
  intro p hi hj
  obtain hij | hji := lt_or_gt_of_ne h
  · have hn : i.val + 1 ≤ j.val := hij
    have hr : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hn
    linarith [hi.1.2, hj.1.1]
  · have hn : j.val + 1 ≤ i.val := hji
    have hr : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hn
    linarith [hj.1.2, hi.1.1]

def transverseCoord : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The identity presentation on `n` directed bands, including the empty graph for `n = 0`. -/
def verticalSurface {n : ℕ} (dir : Fin n → Base) : RibbonSurface n n where
  toRibbonPieces := verticalPieces dir
  arity q := q.elim0
  ends := verticalEnds n
  interval q := q.elim0
  ordered q := q.elim0
  base_eq i e := by cases e <;> exact verticalBand_base i (dir i) _
  disjoint_bands := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hi hj
    exact Set.disjoint_left.mp (standardInterval_disjoint hij p.2.2)
      ((mem_verticalBand_iff _ _ _).1 hi).1 ((mem_verticalBand_iff _ _ _).1 hj).1
  disjoint_annuli i := i.elim0
  disjoint_coupons i := i.elim0
  band_annulus _ a := a.elim0
  coupon_annulus q := q.elim0
  band_coupon _ q := q.elim0
  in_slab p h := ((mem_verticalPieces dir p).1 h).2
  smooth_seams p _ := by
    refine ⟨Set.univ, transverseCoord, isOpen_univ, trivial, transverseCoord.contDiff,
      ?_, fun x hx ↦ ?_⟩
    · rw [transverseCoord.hasFDerivAt.fderiv]
      intro h
      have h' := DFunLike.congr_fun h (0,1,0)
      norm_num [transverseCoord] at h'
    · obtain ⟨⟨_, hx'⟩, _⟩ := (mem_verticalPieces dir x).1 hx.2
      exact hx'.2.1
  orientation := by
    refine ⟨fun _ ↦ (0,-1,0), continuousOn_const, ?_, fun a ↦ a.elim0, fun q ↦ q.elim0,
      fun _ _ _ ↦ ?_⟩
    · intro i p _
      change 0 < orientedVolume (fderiv ℝ (rectangleParam i) p _) (fderiv ℝ (rectangleParam i) p _) _
      rw [rectangleParam_fderiv]
      norm_num [orientedVolume, verticalLinear]
    · norm_num [orientedVolume]
  collars := by
    refine ⟨1 / 4, by norm_num, by norm_num, fun p hp ↦ ?_, fun p hp ↦ ?_⟩ <;>
      rw [mem_verticalPieces] <;> exact and_iff_left ⟨by linarith [hp.1], by linarith [hp.2]⟩

end

end Turaev94.RibbonGraphs
