/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.LinkDiagram
import Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection

/-!
# Mixed crossings of two closed components

The two directed overcrossing sums agree. In the difference of the sums
each crossing contributes its intersection sign in the picture plane,
and the algebraic intersection of two closed plane curves vanishes.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.FramedLinkDiagram

open Set Real
open scoped ContDiff

noncomputable section

private abbrev Plane := Fin 2 → ℝ
private abbrev period := 2 * π
private abbrev AngleParam := Ico (0 : ℝ) period

variable {m : ℕ} (L : FramedLinkDiagram m)

private def angles (p : LinkParameter m × LinkParameter m) : Plane := ![p.1.2.val,p.2.2.val]

private def over (i j : Fin m) : Finset Plane := by
  classical
  exact (L.finite_crossings.toFinset.filter (fun p ↦ p.1.1 = i ∧ p.2.1 = j)).image angles

private theorem mem_over (i j : Fin m) (x : Plane) :
    x ∈ over L i j ↔ x 0 ∈ Ico 0 period ∧ x 1 ∈ Ico 0 period ∧
      L.plane i (x 0) = L.plane j (x 1) ∧ L.depth j (x 1) < L.depth i (x 0) := by
  classical
  constructor
  · intro hx
    obtain ⟨⟨⟨_,t⟩,⟨_,u⟩⟩,h,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨mem,rfl,rfl⟩ := Finset.mem_filter.mp h
    exact ⟨t.property,u.property,L.finite_crossings.mem_toFinset.mp mem⟩
  · rintro ⟨ht,hu,eq,d⟩
    let p : LinkParameter m × LinkParameter m := ((i,⟨x 0,ht⟩),(j,⟨x 1,hu⟩))
    refine Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr
      ⟨L.finite_crossings.mem_toFinset.mpr ⟨eq,d⟩,rfl,rfl⟩,?_⟩
    ext k
    fin_cases k <;> rfl

private def area (i j : Fin m) (x : Plane) : ℝ :=
  (deriv (L.plane i) (x 0)).re * (deriv (L.plane j) (x 1)).im -
  (deriv (L.plane i) (x 0)).im * (deriv (L.plane j) (x 1)).re

private theorem area_ne (i j : Fin m) {x : Plane} (h : x ∈ over L i j) : area L i j x ≠ 0 := by
  obtain ⟨ht,hu,he,hd⟩ := (mem_over L i j x).mp h
  exact L.transverse ((i,⟨x 0,ht⟩),(j,⟨x 1,hu⟩)) ⟨he,hd⟩

private theorem sum_over (i j : Fin m) : L.overcrossingSum i j =
    ∑ x ∈ over L i j, if 0 < area L i j x then (1 : ℤ) else -1 := by
  classical
  rw [overcrossingSum,← Finset.sum_filter,over,Finset.sum_image]
  · apply Finset.sum_congr rfl
    rintro ⟨⟨_,t⟩,⟨_,u⟩⟩ hp
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hp
    rfl
  · rintro ⟨⟨a,t⟩,⟨b,u⟩⟩ hp ⟨⟨a',t'⟩,⟨b',u'⟩⟩ hq eq
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hq
    exact Prod.ext (Prod.ext rfl (Subtype.ext (congrFun eq 0))) (Prod.ext rfl (Subtype.ext (congrFun eq 1)))

private def swap : Plane ↪ Plane :=
  ⟨fun x ↦ ![x 1,x 0],fun _ _ h ↦ by ext k; fin_cases k; exact congrFun h 1; exact congrFun h 0⟩

private theorem swap_swap (x : Plane) : swap (swap x) = x := by ext k; fin_cases k <;> rfl

private def displacement (i j : Fin m) (x : Plane) : Plane :=
  let z := L.plane i (x 0) - L.plane j (x 1)
  ![z.re,z.im]

private theorem smooth_displacement (i j : Fin m) : ContDiff ℝ ∞ (displacement L i j) := by
  let z (x : Plane) := L.plane i (x 0) - L.plane j (x 1)
  have h : ContDiff ℝ ∞ z := ((L.smooth_plane i).comp (contDiff_apply ℝ _ 0)).sub
    ((L.smooth_plane j).comp (contDiff_apply ℝ _ 1))
  apply contDiff_pi.mpr
  intro k
  fin_cases k
  · exact Complex.reCLM.contDiff.comp h
  · exact Complex.imCLM.contDiff.comp h

private theorem det_displacement (i j : Fin m) (x : Plane) :
    (fderiv ℝ (displacement L i j) x).det = -area L i j x := by
  let pr (k : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k
  let z (y : Plane) := L.plane i (y 0) - L.plane j (y 1)
  have d := (((L.smooth_plane i).differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt.comp x
    (pr 0).hasFDerivAt).sub ((((L.smooth_plane j).differentiable (by simp) (x 1)).hasDerivAt.hasFDerivAt.comp x
    (pr 1).hasFDerivAt))
  let A := ContinuousLinearMap.pi (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) ![Complex.reCLM,Complex.imCLM]
  have df := (A.hasFDerivAt.comp x d).fderiv
  have repr : displacement L i j = A ∘ z := by
    funext y k
    fin_cases k <;> rfl
  rw [repr]
  change (fderiv ℝ (A ∘ ((L.plane i ∘ pr 0) - (L.plane j ∘ pr 1))) x).det = _
  rw [df]
  change LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)),LinearMap.toMatrix_eq_toMatrix',Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply,A,pr,area]
  ring

private theorem exists_common_cut (S : Finset Plane)
    (bounded : ∀ x ∈ S, ∀ k, x k ∈ Ico 0 period) :
    ∃ b : ℝ, 0 < b ∧ b < period ∧ ∀ x ∈ S, ∀ k, x k < b := by
  classical
  let coords := insert 0 (S.image (· 0) ∪ S.image (· 1))
  let M := coords.max' (Finset.insert_nonempty ..)
  have bound {x} (hx : x ∈ S) (k : Fin 2) : x k ≤ M := by
    apply Finset.le_max'
    apply Finset.mem_insert_of_mem
    fin_cases k
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have lt : M < period := by
    have hm : M ∈ coords := Finset.max'_mem ..
    rcases Finset.mem_insert.mp hm with h | h
    · exact h.trans_lt two_pi_pos
    · rcases Finset.mem_union.mp h with h | h <;> obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h <;> rw [← he]
      · exact (bounded _ hx 0).2
      · exact (bounded _ hx 1).2
  obtain ⟨b,hMb,hb⟩ := exists_between lt
  exact ⟨b,(Finset.le_max' coords 0 (Finset.mem_insert_self ..)).trans_lt hMb,hb,
    fun _ hx k ↦ (bound hx k).trans_lt hMb⟩

private theorem fiber_on_cut (S : Finset Plane) (predicate : Plane → Prop)
    (members : ∀ x, x ∈ S ↔ x 0 ∈ Ico 0 period ∧ x 1 ∈ Ico 0 period ∧ predicate x)
    (period_pred : ∀ i x, predicate x → predicate (x + Pi.single i period))
    (b : ℝ) (bpos : 0 < b) (hb : b < period) (bound : ∀ x ∈ S, ∀ k, x k < b) :
    let K := Icc (fun _ : Fin 2 ↦ b-period) (fun _ ↦ b-period+period)
    (∀ x, x ∈ S ↔ x ∈ K ∧ predicate x) ∧ ∀ x ∈ S, x ∈ interior K := by
  let a := b-period
  have ha : a < 0 := sub_neg.mpr hb
  have ab : a + period = b := sub_add_cancel ..
  have interiorS {x : Plane} (hx : x ∈ S) : x ∈ interior (Icc (fun _ ↦ a) (fun _ ↦ a+period)) := by
    let W := univ.pi (fun _ : Fin 2 ↦ Ioo a b)
    have op : IsOpen W := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
    apply interior_maximal (t := W) _ op
    · intro k _
      have low : 0 ≤ x k := by
        fin_cases k
        · exact ((members _).mp hx).1.1
        · exact ((members _).mp hx).2.1.1
      exact ⟨ha.trans_le low,bound _ hx k⟩
    · exact fun y hy ↦ ⟨fun k ↦ (hy k trivial).1.le,fun k ↦ ab ▸ (hy k trivial).2.le⟩
  refine ⟨fun x ↦ ⟨fun hx ↦ ⟨interior_subset (interiorS hx),((members _).mp hx).2.2⟩,?_⟩,
    fun _ hx ↦ interiorS hx⟩
  rintro ⟨hx,h⟩
  let y : Plane := fun k ↦ if x k < 0 then x k + period else x k
  have hy (k) : y k ∈ Ico 0 period := by
    have low := hx.1 k
    have high := hx.2 k
    change b - period ≤ x k at low
    change x k ≤ a + period at high
    rw [ab] at high
    dsimp [y]
    split_ifs <;> constructor <;> linarith
  have pr : predicate (if x 0 < 0 then x + Pi.single 0 period else x) := by
    split_ifs
    · exact period_pred 0 x h
    · exact h
  have yy : y = (if x 1 < 0 then
      (if x 0 < 0 then x + Pi.single 0 period else x) + Pi.single 1 period else
      if x 0 < 0 then x + Pi.single 0 period else x) := by
    funext k
    fin_cases k <;> split_ifs <;> simp_all [y]
  have py : predicate y := by
    rw [yy]
    by_cases hh : x 1 < 0
    · rw [ite_eq_left hh]
      exact period_pred 1 _ pr
    · rwa [ite_eq_right hh]
  have mem := (members y).mpr ⟨hy 0,hy 1,py⟩
  have equal : y = x := by
    funext k
    have small := bound _ mem k
    have low : b - period ≤ x k := hx.1 k
    dsimp only [y] at small ⊢
    split_ifs at small ⊢ <;> first | rfl | linarith
  exact equal ▸ mem

/-- For distinct components the signed count of the crossings with the first
component above the second equals the count with the second above the first. -/
theorem overcrossingSum_symm (i j : Fin m) : L.overcrossingSum i j = L.overcrossingSum j i := by
  classical
  by_cases eq : i = j
  · rw [eq]
  let S := over L i j ∪ (over L j i).map swap
  have flipped (x : Plane) : x ∈ (over L j i).map swap ↔ swap x ∈ over L j i := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      rwa [swap_swap]
    · exact fun hx ↦ Finset.mem_map.mpr ⟨_,hx,swap_swap _⟩
  have members (x : Plane) : x ∈ S ↔ x 0 ∈ Ico 0 period ∧ x 1 ∈ Ico 0 period ∧
      L.plane i (x 0) = L.plane j (x 1) := by
    rw [Finset.mem_union,flipped,mem_over,mem_over]
    change (_ ∧ _ ∧ _ ∧ _) ∨ (x 1 ∈ _ ∧ x 0 ∈ _ ∧ L.plane j (x 1) = L.plane i (x 0) ∧ _) ↔ _
    constructor
    · rintro (⟨ht,hu,h,_⟩ | ⟨hu,ht,h,_⟩)
      · exact ⟨ht,hu,h⟩
      · exact ⟨ht,hu,h.symm⟩
    · rintro ⟨ht,hu,h⟩
      rcases lt_trichotomy (L.depth j (x 1)) (L.depth i (x 0)) with d | d | d
      · exact Or.inl ⟨ht,hu,h,d⟩
      · have same : L.lifted (i,⟨x 0,ht⟩) = L.lifted (j,⟨x 1,hu⟩) :=
          Prod.ext (congrArg Complex.re h) (Prod.ext (congrArg Neg.neg d.symm) (congrArg Complex.im h))
        exact (eq (congrArg Prod.fst (L.embedded same))).elim
      · exact Or.inr ⟨hu,ht,h.symm,d⟩
  have zero (x : Plane) : displacement L i j x = 0 ↔ L.plane i (x 0) = L.plane j (x 1) := by
    constructor
    · intro h
      apply sub_eq_zero.mp
      exact Complex.ext (congrFun h 0) (congrFun h 1)
    · intro h
      ext k
      fin_cases k <;> simp [displacement,h]
  have periodic (k : Fin 2) (x : Plane) : displacement L i j (x + Pi.single k period) = displacement L i j x := by
    fin_cases k
    · simp [displacement,show L.plane i (x 0 + period) = _ from L.periodic_plane i (x 0)]
    · simp [displacement,show L.plane j (x 1 + period) = _ from L.periodic_plane j (x 1)]
  have bounded (x) (hx : x ∈ S) (k : Fin 2) : x k ∈ Ico 0 period := by
    fin_cases k
    · exact ((members _).mp hx).1
    · exact ((members _).mp hx).2.1
  obtain ⟨b,bpos,hb,bound⟩ := exists_common_cut S bounded
  let a := b-period
  obtain ⟨roots,interiorS⟩ := fiber_on_cut S (fun x ↦ displacement L i j x = 0)
    (fun x ↦ by rw [zero]; exact members x) (fun k x h ↦ (periodic k x).trans h) b bpos hb bound
  have mirror (x : Plane) : area L i j (swap x) = -area L j i x := by
    change (deriv (L.plane i) (x 1)).re * (deriv (L.plane j) (x 0)).im -
      (deriv (L.plane i) (x 1)).im * (deriv (L.plane j) (x 0)).re = _
    unfold area
    ring
  have nz (x) (hx : x ∈ S) : (fderiv ℝ (displacement L i j) x).det ≠ 0 := by
    rw [det_displacement,neg_ne_zero]
    rcases Finset.mem_union.mp hx with h | h
    · exact area_ne L i j h
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
      rw [mirror]
      exact neg_ne_zero.mpr (area_ne L j i hy)
  have total := PlanarIntersection.sum_sign_det_eq_zero _ (smooth_displacement L i j) a period
    two_pi_pos periodic S roots (fun x hx ↦ ⟨interiorS x hx,nz x hx⟩)
  have disj : Disjoint (over L i j) ((over L j i).map swap) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ((mem_over L i j x).mp hx).2.2.2.not_gt ((mem_over L j i _).mp ((flipped x).mp hy)).2.2.2
  rw [Finset.sum_union disj,Finset.sum_map] at total
  simp only [det_displacement,mirror,neg_neg] at total
  rw [sum_over,sum_over]
  have neg (x) (hx : x ∈ over L i j) :
      (if 0 < -area L i j x then (1 : ℤ) else -1) = -(if 0 < area L i j x then 1 else -1) := by
    rcases (area_ne L i j hx).lt_or_gt with h | h <;> simp [h,h.not_gt]
  rw [Finset.sum_congr rfl neg,Finset.sum_neg_distrib] at total
  omega

/-- Either directed mixed crossing count computes the off-diagonal surgery entry. -/
theorem linkingMatrix_eq_overcrossingSum {i j : Fin m} (h : i ≠ j) :
    L.linkingMatrix i j = L.overcrossingSum i j := by
  rw [linkingMatrix,ite_eq_right h,L.overcrossingSum_symm j i]
  omega

end
end Turaev94.KirbyCalculus.FramedLinkDiagram
