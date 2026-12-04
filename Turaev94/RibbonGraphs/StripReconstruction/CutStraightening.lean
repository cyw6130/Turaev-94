/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Turaev94.RibbonGraphs.RealizationProofs.SlicedAffineHeight
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Horizontal straightening of ordered cut intervals

At each height the endpoints of the cut intervals are ordered points on the real line.
Smooth nondecreasing interpolation in both directions gives two expansions that agree
on corresponding endpoints. Composing the first expansion with the inverse of the second
straightens all the endpoints at once. A height cutoff localizes the isotopy to the cut slab.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function HeightShift
open scoped Topology ContDiff

private abbrev Mark := (ℝ → ℝ) × (ℝ → ℝ)

private theorem exists_interpolant (marks : List Mark)
    (smooth : ∀ a ∈ marks, ContDiff ℝ ∞ a.1 ∧ ContDiff ℝ ∞ a.2)
    (sorted : marks.Pairwise (fun a b ↦ ∀ z, a.1 z < b.1 z ∧ a.2 z < b.2 z)) :
    ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, Monotone (fun x ↦ f (z,x))) ∧
      (∀ a ∈ marks, ∀ z, f (z,a.1 z) = a.2 z) ∧
      ∀ a, marks.head? = some a → ∀ z x, x ≤ a.1 z → f (z,x) = a.2 z := by
  induction marks with
  | nil =>
    exact ⟨fun _ ↦ 0,contDiff_const,fun _ ↦ monotone_const,by simp,by simp⟩
  | cons a tail ih =>
    have sa := smooth a List.mem_cons_self
    rcases tail with _ | ⟨b,rest⟩
    · refine ⟨fun p ↦ a.2 p.1,sa.2.comp contDiff_fst,fun _ _ _ _ ↦ le_rfl,?_,?_⟩
      · rintro c hc z
        obtain rfl := List.mem_singleton.mp hc
        rfl
      · intro c hc
        cases hc
        exact fun _ _ _ ↦ rfl
    have order := List.pairwise_cons.mp sorted
    have sb := smooth b (List.mem_cons_of_mem _ List.mem_cons_self)
    have gap := order.1 b List.mem_cons_self
    obtain ⟨f,sf,mf,atMark,before⟩ := ih (fun c hc ↦ smooth c (List.mem_cons_of_mem _ hc)) order.2
    let step (p : ℝ × ℝ) := rise (a.1 p.1) (b.1 p.1) p.2
    let g (p : ℝ × ℝ) := f p + (b.2 p.1-a.2 p.1)*(step p-1)
    have ss : ContDiff ℝ ∞ step := Real.smoothTransition.contDiff.comp
      ((contDiff_snd.sub (sa.1.comp contDiff_fst)).div
        ((sb.1.comp contDiff_fst).sub (sa.1.comp contDiff_fst)) (fun p ↦ (sub_pos.mpr (gap p.1).1).ne'))
    have below (z x) (hx : x ≤ a.1 z) : g (z,x) = a.2 z := by
      dsimp only [g, step]
      rw [rise_zero (gap z).1 hx, before b rfl z x (hx.trans (gap z).1.le)]
      ring
    refine ⟨g,sf.add (((sb.2.comp contDiff_fst).sub (sa.2.comp contDiff_fst)).mul
      (ss.sub contDiff_const)),?_,?_,?_⟩
    · intro z x y le
      apply add_le_add (mf z le)
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (gap z).2.le)
      exact sub_le_sub_right (Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_right le _) (sub_pos.mpr (gap z).1).le)) 1
    · intro c hc z
      rcases List.mem_cons.mp hc with rfl | hc
      · exact below z _ le_rfl
      have le : b.1 z ≤ c.1 z := by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_rfl
        · exact ((List.pairwise_cons.mp order.2).1 c hc z).1.le
      dsimp only [g,step]
      rw [rise_one (gap z).1 le,atMark c hc z,sub_self,mul_zero,add_zero]
    · intro c hc
      cases hc
      exact below

private theorem smooth_horizontal_inverse (h : (ℝ × ℝ) × ℝ → ℝ) (sh : ContDiff ℝ ∞ h)
    (pos : ∀ a x, 0 < deriv (fun w ↦ h (a,w)) x)
    (onto : ∀ a, Surjective (fun x ↦ h (a,x))) :
    ∃ g : (ℝ × ℝ) × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ a x, g (a,h (a,x)) = x) ∧ ∀ a x, h (a,g (a,x)) = x := by
  let F (p : (ℝ × ℝ) × ℝ) := (p.1,h p)
  have bij : Bijective F := by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ eq
      obtain ⟨rfl,he⟩ := Prod.mk.inj eq
      exact Prod.ext rfl ((strictMono_of_deriv_pos (pos a)).injective he)
    · rintro ⟨a,x⟩
      obtain ⟨y,hy⟩ := onto a x
      exact ⟨(a,y),Prod.ext rfl hy⟩
  let E := Equiv.ofBijective F bij
  have sf : ContDiff ℝ ∞ F := contDiff_fst.prodMk sh
  have inv : ContDiff ℝ ∞ E.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨p,rfl⟩ := bij.surjective y
    let L := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (fderiv ℝ h p)
    have speed : fderiv ℝ h p (0,1) = deriv (fun w ↦ h (p.1,w)) p.2 :=
      ((sh.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
    have inj : Injective L := by
      apply (injective_iff_map_eq_zero L).2
      rintro ⟨a,b⟩ he
      obtain rfl : a = 0 := congrArg Prod.fst he
      have hz : fderiv ℝ h p (0,b) = 0 := congrArg Prod.snd he
      rw [show ((0,b) : (ℝ × ℝ) × ℝ) = b • (0,1) by simp, map_smul, speed] at hz
      exact Prod.ext rfl (eq_zero_of_ne_zero_of_mul_right_eq_zero (pos p.1 p.2).ne' hz)
    let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
    have hd : HasFDerivAt F e.toContinuousLinearMap p :=
      hasFDerivAt_fst.prodMk (sh.differentiable (by decide) p).hasFDerivAt
    apply (sf.contDiffAt.to_localInverse hd (by decide)).congr_of_eventuallyEq
    exact (sf.contDiffAt.hasStrictFDerivAt hd (by decide)).localInverse_unique
      (Eventually.of_forall E.symm_apply_apply)
  refine ⟨fun p ↦ (E.symm p).2,inv.snd,fun a x ↦ congrArg Prod.snd (E.symm_apply_apply (a,x)),?_⟩
  intro a x
  have eq := E.apply_symm_apply (a,x)
  have fst : (E.symm (a,x)).1 = a := congrArg Prod.fst eq
  exact (congrArg h (Prod.ext fst.symm rfl : (a,(E.symm (a,x)).2) = E.symm (a,x))).trans
    (congrArg Prod.snd eq)

private theorem exists_horizontal_expansion {f : ℝ × ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (mf : ∀ z, Monotone (fun x ↦ f (z,x))) {χ : ℝ → ℝ} (sχ : ContDiff ℝ ∞ χ)
    (nn : ∀ z, 0 ≤ χ z) (bottom : χ 0 = 0) (top : χ 1 = 0) :
    ∃ (I : AmbientIsotopy) (g : (ℝ × ℝ) × ℝ → ℝ),
      (∀ t (p : Space),
        I.forward (t,p) = (p.1 + Real.smoothTransition t * χ p.2.2 * f (p.2.2,p.1),p.2)) ∧
      (∀ t (p : Space), I.backward (t,p) = (g ((t,p.2.2),p.1),p.2)) ∧
      (∀ a, StrictMono (fun x ↦ g (a,x))) ∧ ∀ t z x,
        g ((t,z),x + Real.smoothTransition t * χ z * f (z,x)) = x := by
  let h (p : (ℝ × ℝ) × ℝ) :=
    p.2 + Real.smoothTransition p.1.1 * χ p.1.2 * f (p.1.2,p.2)
  have sh : ContDiff ℝ ∞ h := contDiff_snd.add
    (((Real.smoothTransition.contDiff.comp contDiff_fst.fst).mul (sχ.comp contDiff_fst.snd)).mul
      (sf.comp (contDiff_fst.snd.prodMk contDiff_snd)))
  have inc (a : ℝ × ℝ) : Monotone (fun x ↦ Real.smoothTransition a.1 * χ a.2 * f (a.2,x)) :=
    fun _ _ le ↦ mul_le_mul_of_nonneg_left (mf a.2 le) (mul_nonneg (Real.smoothTransition.nonneg _) (nn _))
  have pos (a : ℝ × ℝ) (x : ℝ) : 0 < deriv (fun w ↦ h (a,w)) x := by
    have sd : DifferentiableAt ℝ (fun w ↦ f (a.2,w)) x := (sf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) x
    have hd := (hasDerivAt_id x).add (sd.hasDerivAt.const_mul (Real.smoothTransition a.1 * χ a.2))
    rw [show deriv (fun w ↦ h (a,w)) x = _ from hd.deriv]
    have hn := (inc a).deriv_nonneg (x := x)
    rw [(sd.hasDerivAt.const_mul (Real.smoothTransition a.1 * χ a.2)).deriv] at hn
    exact add_pos_of_pos_of_nonneg zero_lt_one hn
  have onto (a : ℝ × ℝ) : Surjective (fun x ↦ h (a,x)) := by
    intro y
    let k := Real.smoothTransition a.1 * χ a.2 * f (a.2,0)
    let l := min 0 (y-k)
    let r := max 0 (y-k)
    have low := inc a (min_le_left 0 (y-k))
    have high := inc a (le_max_left 0 (y-k))
    change _ ≤ k at low
    change k ≤ _ at high
    have hl : h (a,l) ≤ y := by
      change l + _ ≤ y
      exact (add_le_add (min_le_right ..) low).trans_eq (sub_add_cancel _ _)
    have hr : y ≤ h (a,r) := by
      change y ≤ r + _
      exact (sub_add_cancel y k).symm.trans_le (add_le_add (le_max_right ..) high)
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc ((min_le_left ..).trans (le_max_left ..) : l ≤ r)
      (sh.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show y ∈ Icc (h (a,l)) (h (a,r)) from ⟨hl,hr⟩)
    exact ⟨x,hx⟩
  obtain ⟨g,sg,left,right⟩ := smooth_horizontal_inverse h sh pos onto
  let lift (k : (ℝ × ℝ) × ℝ → ℝ) (p : ℝ × Space) :=
    (k ((p.1,p.2.2.2),p.2.1),p.2.2)
  have sl {k : (ℝ × ℝ) × ℝ → ℝ} (sk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (lift k) :=
    (sk.comp ((contDiff_fst.prodMk contDiff_snd.snd.snd).prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd
  refine ⟨{
    forward := lift h, backward := lift g, smooth := sl sh, smooth_inv := sl sg
    maps_slab := fun _ _ _ hp ↦ hp, inv_maps_slab := fun _ _ _ hp ↦ hp
    left_inv := fun t _ p _ ↦ Prod.ext (left (t,p.2.2) p.1) rfl
    right_inv := fun t _ p _ ↦ Prod.ext (right (t,p.2.2) p.1) rfl
    start := fun p _ ↦ Prod.ext (by simp [lift,h]) rfl
    fixed := fun t _ p hz ↦ Prod.ext (by rcases hz with hz | hz <;> simp [lift,h,hz,bottom,top]) rfl
    },g,fun _ _ ↦ rfl,fun _ _ ↦ rfl,?_,fun t z x ↦ left (t,z) x⟩
  intro a x y lt
  apply (strictMono_of_deriv_pos (pos a)).lt_iff_lt.mp
  rwa [right,right]

/-- Match two ordered families of horizontal coordinates throughout the middle half
of a cut slab. The isotopy is the identity outside the slab and acts by an increasing
map of each horizontal line at every time. The functions need only be smooth on the slab. -/
theorem exists_horizontal_isotopy_matching_marks {n : ℕ} {c δ : ℝ}
    (hδ : 0 < δ) (lower : δ ≤ c) (upper : c + δ ≤ 1)
    (source target : Fin n → ℝ → ℝ)
    (smooth : ∀ i z, |z-c| ≤ δ → ContDiffAt ℝ ∞ (source i) z ∧ ContDiffAt ℝ ∞ (target i) z)
    (order : ∀ z, |z-c| ≤ δ → StrictMono (fun i ↦ source i z) ∧ StrictMono (fun i ↦ target i z)) :
    ∃ (I : AmbientIsotopy) (ψ : ℝ → ℝ → ℝ → ℝ),
      (∀ t (p : Space), I.forward (t,p) = (ψ t p.2.2 p.1,p.2)) ∧
      (∀ t z, StrictMono (ψ t z)) ∧ (∀ t z x, δ ≤ |z-c| → ψ t z x = x) ∧
      ∀ i z, |z-c| ≤ δ/2 → ψ 1 z (source i z) = target i z := by
  let χ : ContDiffBump c := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  have off {z : ℝ} (hz : δ ≤ |z-c|) : χ z = 0 :=
    χ.zero_of_le_dist (Real.dist_eq z c ▸ hz)
  have inside {z : ℝ} (hz : |z-c| ≤ δ/2) : χ z = 1 :=
    χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Real.dist_eq z c ▸ hz))
  let clip (z : ℝ) := c + χ z * (z-c)
  have sclip : ContDiff ℝ ∞ clip := contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  have lands (z : ℝ) : |clip z-c| ≤ δ := by
    dsimp only [clip]
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg χ.nonneg]
    rcases le_total |z-c| δ with hz | hz
    · exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans hz
    · rw [off hz,zero_mul]
      exact hδ.le
  have agrees {z : ℝ} (hz : |z-c| ≤ δ/2) : clip z = z := by
    dsimp only [clip]
    rw [inside hz,one_mul,add_sub_cancel]
  have interpolate (a b : Fin n → ℝ → ℝ)
      (sm : ∀ i z, |z-c| ≤ δ → ContDiffAt ℝ ∞ (a i) z ∧ ContDiffAt ℝ ∞ (b i) z)
      (ord : ∀ z, |z-c| ≤ δ → StrictMono (fun i ↦ a i z) ∧ StrictMono (fun i ↦ b i z)) :
      ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, Monotone (fun x ↦ f (z,x))) ∧
        ∀ i z, |z-c| ≤ δ/2 → f (z,a i z) = b i z := by
    let m (i : Fin n) : Mark := (a i ∘ clip,b i ∘ clip)
    have sm' (i : Fin n) : ContDiff ℝ ∞ (m i).1 ∧ ContDiff ℝ ∞ (m i).2 :=
      ⟨contDiff_iff_contDiffAt.mpr fun z ↦ ((sm i _ (lands z)).1.comp z sclip.contDiffAt),
       contDiff_iff_contDiffAt.mpr fun z ↦ ((sm i _ (lands z)).2.comp z sclip.contDiffAt)⟩
    obtain ⟨f,sf,mf,hit,_⟩ := exists_interpolant (List.ofFn m)
      (fun p hp ↦ by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp; exact sm' i)
      (List.pairwise_ofFn.mpr (fun {i j} lt z ↦ ⟨(ord _ (lands z)).1 lt,(ord _ (lands z)).2 lt⟩))
    refine ⟨f,sf,mf,fun i z hz ↦ ?_⟩
    have eq := hit (m i) (List.mem_ofFn.mpr ⟨i,rfl⟩) z
    simpa only [m,Function.comp_apply,agrees hz] using eq
  obtain ⟨f,sf,mf,hit⟩ := interpolate source target smooth order
  obtain ⟨g,sg,mg,back⟩ := interpolate target source
    (fun i z hz ↦ (smooth i z hz).symm) (fun z hz ↦ (order z hz).symm)
  have bottom : χ 0 = 0 := off (by simpa only [zero_sub,abs_neg,abs_of_nonneg (hδ.le.trans lower)] using lower)
  have top : χ 1 = 0 := off (by rw [abs_of_nonneg (by linarith : 0 ≤ 1-c)]; linarith)
  obtain ⟨A,_,fa,_,_,_⟩ := exists_horizontal_expansion sf mf χ.contDiff χ.nonneg' bottom top
  obtain ⟨B,inv,_,bi,mi,li⟩ := exists_horizontal_expansion sg mg χ.contDiff χ.nonneg' bottom top
  let ψ (t z x : ℝ) := inv ((t,z),x + Real.smoothTransition t * χ z * f (z,x))
  refine ⟨A.trans B.symm,ψ,?_,?_,?_,?_⟩
  · intro t p
    change B.backward (t,A.forward (t,p)) = _
    rw [fa,bi]
  · intro t z x y h
    exact mi (t,z) (add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (mf z h.le)
      (mul_nonneg (Real.smoothTransition.nonneg _) χ.nonneg)))
  · intro t z x hz
    simpa only [ψ,off hz,mul_zero,zero_mul,add_zero] using li t z x
  · intro i z hz
    simpa only [ψ,Real.smoothTransition.one,inside hz,one_mul,hit i z hz,back i z hz,add_comm]
      using li 1 z (target i z)


/-- Straighten finitely many moving planar intervals to the standard boundary intervals
throughout the middle half of a cut slab, fixing the complement of the slab. -/
theorem exists_horizontal_isotopy_standardIntervals {n : ℕ} {c δ : ℝ}
    (hδ : 0 < δ) (lower : δ ≤ c) (upper : c + δ ≤ 1)
    (lo hi : Fin n → ℝ → ℝ)
    (smooth : ∀ i z, |z-c| ≤ δ → ContDiffAt ℝ ∞ (lo i) z ∧ ContDiffAt ℝ ∞ (hi i) z)
    (width : ∀ i z, |z-c| ≤ δ → lo i z < hi i z)
    (separated : ∀ i j, i < j → ∀ z, |z-c| ≤ δ → hi i z < lo j z) :
    ∃ (I : AmbientIsotopy) (ψ : ℝ → ℝ → ℝ → ℝ),
      (∀ t (p : Space), I.forward (t,p) = (ψ t p.2.2 p.1,p.2)) ∧
      (∀ t z, StrictMono (ψ t z)) ∧ (∀ t z x, δ ≤ |z-c| → ψ t z x = x) ∧
      ∀ i z, |z-c| ≤ δ/2 →
        I.endpoint '' ((fun x : ℝ ↦ (x,0,z)) '' Icc (lo i z) (hi i z)) = standardInterval i z := by
  let sides (a b : Fin n → ℝ → ℝ) (k : Fin (n*2)) :=
    if (finProdFinEquiv.symm k).2 = (0 : Fin 2) then a (finProdFinEquiv.symm k).1
      else b (finProdFinEquiv.symm k).1
  have atSide (a b : Fin n → ℝ → ℝ) (i : Fin n) (j : Fin 2) :
      sides a b (finProdFinEquiv (i,j)) = if j = 0 then a i else b i := by
    simp only [sides,Equiv.symm_apply_apply]
  have ordered {a b : Fin n → ℝ → ℝ} {z : ℝ} (w : ∀ i, a i z < b i z)
      (sep : ∀ i j, i < j → b i z < a j z) : StrictMono (fun k ↦ sides a b k z) := by
    intro k m h
    obtain ⟨⟨i,u⟩,rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨j,v⟩,rfl⟩ := finProdFinEquiv.surjective m
    change sides a b (finProdFinEquiv (i,u)) z < sides a b (finProdFinEquiv (j,v)) z
    rw [atSide,atSide]
    change u.val + 2*i.val < v.val + 2*j.val at h
    have huv := u.isLt
    have hv := v.isLt
    rcases lt_trichotomy i j with lt | rfl | gt
    · have gap := sep _ _ lt
      split <;> split
      · exact (w i).trans gap
      · exact (w i).trans (gap.trans (w j))
      · exact gap
      · exact gap.trans (w j)
    · have u0 : u = 0 := Fin.ext (by change u.val = 0; omega)
      have v1 : v ≠ 0 := by intro eq; subst v; simp only [Fin.val_zero] at h; omega
      rw [ite_eq_left u0,ite_eq_right v1]
      exact w i
    · have := Fin.lt_def.mp gt
      omega
  let l (i : Fin n) (_ : ℝ) := (i.val : ℝ) + 1 - 1/10
  let r (i : Fin n) (_ : ℝ) := (i.val : ℝ) + 1 + 1/10
  obtain ⟨I,ψ,move,mono,fixed,hit⟩ := exists_horizontal_isotopy_matching_marks hδ lower upper
    (sides lo hi) (sides l r) (fun k z hz ↦ by
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
      rw [atSide,atSide]
      split
      · exact ⟨(smooth i z hz).1,contDiffAt_const⟩
      · exact ⟨(smooth i z hz).2,contDiffAt_const⟩) (fun z hz ↦
      ⟨ordered (fun i ↦ width i z hz) (fun i j lt ↦ separated i j lt z hz),
        ordered (fun i ↦ by dsimp only [l,r]; linarith) (fun i j lt ↦ by
          have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt lt
          dsimp only [r,l]; linarith only [h])⟩)
  refine ⟨I,ψ,move,mono,fixed,fun i z hz ↦ ?_⟩
  have bot := hit (finProdFinEquiv (i,0)) z hz
  have top := hit (finProdFinEquiv (i,1)) z hz
  rw [atSide,atSide,ite_eq_left rfl,ite_eq_left rfl] at bot
  rw [atSide,atSide,ite_eq_right one_ne_zero,ite_eq_right one_ne_zero] at top
  let line (x : ℝ) : Space := (x,0,z)
  have eq : I.endpoint ∘ line = line ∘ ψ 1 z := funext fun x ↦ move 1 (line x)
  have cont : Continuous (ψ 1 z) := by
    have hl : Continuous line := continuous_id.prodMk continuous_const
    exact (show ψ 1 z = Prod.fst ∘ I.endpoint ∘ line from
      funext fun x ↦ congrArg Prod.fst (move 1 (line x)).symm) ▸
      (I.differentiable_endpoint.continuous.comp hl).fst
  change I.endpoint '' (line '' _) = _
  rw [← image_comp,eq,image_comp,cont.image_Icc_of_strictMono (mono 1 z),bot,top]
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,rfl,rfl⟩
  · rintro ⟨hx,hy,he⟩
    exact ⟨p.1,hx,Prod.ext rfl (Prod.ext hy.symm he.symm)⟩

end Turaev94.RibbonGraphs
