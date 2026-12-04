/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Turaev94.RibbonGraphs.ProjectionProofs.RegularParameters
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Isolated exchanges of center heights

Perturb each of finitely many smooth height tracks by a small multiple of the same time
function supported on the closed unit interval. When inserting a new track, choose the
coefficient to give simple crossings with all earlier tracks and to miss their finitely
many previous coincidences. Thus only one pair of centers exchanges order at any such time.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

/-- A smooth coefficient positive throughout the open movie and zero outside it. -/
def centerTimeWeight (t : ℝ) := Real.smoothTransition t * Real.smoothTransition (1-t)

theorem contDiff_centerTimeWeight : ContDiff ℝ ∞ centerTimeWeight :=
  Real.smoothTransition.contDiff.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem centerTimeWeight_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < centerTimeWeight t :=
  mul_pos (Real.smoothTransition.pos_of_pos ht.1) (Real.smoothTransition.pos_of_pos (sub_pos.mpr ht.2))

theorem abs_centerTimeWeight_le_one (t : ℝ) : |centerTimeWeight t| ≤ 1 := by
  rw [centerTimeWeight, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

theorem centerTimeWeight_eq_zero {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : centerTimeWeight t = 0 := by
  rcases le_or_gt t 0 with h | h
  · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos h) _
  · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr (le_of_not_gt fun lt ↦ ht ⟨h,lt⟩)))

/-- The height track after an endpoint-preserving vertical displacement. -/
def shiftedHeight (z : ℝ → ℝ) (a t : ℝ) := z t + a * centerTimeWeight t

theorem contDiff_shiftedHeight {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z) (a : ℝ) :
    ContDiff ℝ ∞ (shiftedHeight z a) := hz.add (contDiff_const.mul contDiff_centerTimeWeight)

private theorem finite_crossings {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (simple : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t → deriv f t ≠ deriv g t) :
    {t ∈ Icc (0 : ℝ) 1 | f t = g t}.Finite := by
  let S := {t ∈ Icc (0 : ℝ) 1 | f t = g t}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hf.continuous hg.continuous)
  apply hc.finite
  rw [isDiscrete_iff_nhdsNE]
  intro t ht
  by_contra h
  have hu := (show AccPt t (𝓟 S) from ⟨h⟩).uniqueDiffWithinAt
  have d : HasDerivWithinAt g (deriv f t) S t :=
    (hf t).hasDerivAt.hasDerivWithinAt.congr (fun _ h ↦ h.2.symm) ht.2.symm
  exact (simple t ht.1 ht.2) ((d.derivWithin hu).symm.trans ((hg t).hasDerivAt.hasDerivWithinAt.derivWithin hu))

private theorem insert_height {ι : Type*} (s : Finset ι) (z : ℝ → ℝ) (w : ι → ℝ → ℝ)
    (hz : ContDiff ℝ ∞ z) (hw : ∀ i, ContDiff ℝ ∞ (w i)) (B : Finset ℝ)
    (different : ∀ i ∈ s, z 0 ≠ w i 0 ∧ z 1 ≠ w i 1)
    (interior : ∀ t ∈ B, t ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, |b| < ε ∧ ∀ i ∈ s,
      (∀ t ∈ B, shiftedHeight z b t ≠ w i t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, shiftedHeight z b t = w i t →
        deriv (shiftedHeight z b) t ≠ deriv (w i) t := by
  have gd := contDiff_centerTimeWeight.differentiable (by decide)
  let f (i : ι) := z - w i
  have reg (i : s) := HeightTilt.ae_simple_zeros (f i) centerTimeWeight (fun _ ↦ 0)
    ((hz.sub (hw i)).differentiable (by decide)) gd (differentiable_const _)
  have miss (i : s) (t : B) := HeightTilt.ae_affine_ne_zero (f i t) (centerTimeWeight t) 0
    (.inr (.inl (centerTimeWeight_pos (interior t t.property)).ne'))
  obtain ⟨a, ha, hr, avoid⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure (ℝ × ℝ)) 0 hε).ne'
    (ae_restrict_of_ae ((ae_all_iff.mpr reg).and (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (miss i))))
  have small : ‖a‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using ha
  refine ⟨a.1, (norm_fst_le a).trans_lt small, ?_⟩
  intro i hi
  let j : s := ⟨i,hi⟩
  constructor
  · intro t ht eq
    apply avoid j ⟨t,ht⟩
    change z t - w i t + a.1 * centerTimeWeight t + a.2 * 0 = 0
    unfold shiftedHeight at eq
    linear_combination eq
  · intro t ht eq
    have inside : t ∈ Ioo (0 : ℝ) 1 := by
      by_contra h
      have eq' : z t = w i t := by simpa only [shiftedHeight, centerTimeWeight_eq_zero h, mul_zero, add_zero] using eq
      exact (ht.1.eq_or_lt.elim (fun e ↦ (different i hi).1 (e ▸ eq')) (fun h₀ ↦
        (different i hi).2 ((lt_or_eq_of_le ht.2).resolve_left (fun h₁ ↦ h ⟨h₀,h₁⟩) ▸ eq')))
    have he : f i t + a.1 * centerTimeWeight t + a.2 * 0 = 0 := by
      change z t - w i t + a.1 * centerTimeWeight t + a.2 * 0 = 0
      unfold shiftedHeight at eq
      linear_combination eq
    have hn := hr j t (.inl (centerTimeWeight_pos inside).ne') he
    have diff := (hz.differentiable (by decide) t).hasDerivAt.add ((gd t).hasDerivAt.const_mul a.1)
    change deriv (shiftedHeight z a.1) t ≠ _
    rw [show deriv (shiftedHeight z a.1) t = _ from diff.deriv]
    rw [deriv_sub (hz.differentiable (by decide) _) ((hw i).differentiable (by decide) _),
      deriv_const, mul_zero, add_zero] at hn
    exact fun e ↦ hn (by linarith only [e])

private theorem exists_shifted_tracks {ι : Type*} [LinearOrder ι] (z : ι → ℝ → ℝ)
    (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (h₀ : Function.Injective fun i ↦ z i 0) (h₁ : Function.Injective fun i ↦ z i 1)
    {ε : ℝ} (hε : 0 < ε) (s : Finset ι) :
    ∃ (a : ι → ℝ) (B : Finset ℝ), (∀ i, |a i| < ε) ∧ (∀ t ∈ B, t ∈ Ioo (0 : ℝ) 1) ∧
      let w i := shiftedHeight (z i) (a i)
      (∀ i ∈ s, ∀ j ∈ s, i < j → ∀ t ∈ Icc (0 : ℝ) 1, w i t = w j t →
        t ∈ B ∧ deriv (w i) t ≠ deriv (w j) t) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ k ∈ s, ∀ l ∈ s, k < l → ∀ t ∈ Icc (0 : ℝ) 1,
        w i t = w j t → w k t = w l t → (i,j) = (k,l) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ ↦ 0, ∅, by simpa using fun (_ : ι) ↦ hε, by simp, by simp⟩
  | insert m s below ih =>
    obtain ⟨a,B,small,interior,reg,unique⟩ := ih
    let w i := shiftedHeight (z i) (a i)
    have hw i := contDiff_shiftedHeight (hz i) (a i)
    have zero : centerTimeWeight 0 = 0 := centerTimeWeight_eq_zero (by simp)
    have one : centerTimeWeight 1 = 0 := centerTimeWeight_eq_zero (by simp)
    have ends i (hi : i ∈ s) : z m 0 ≠ w i 0 ∧ z m 1 ≠ w i 1 := by
      simp only [w, shiftedHeight, zero, one, mul_zero, add_zero]
      exact ⟨fun e ↦ (below i hi).ne' (h₀ e), fun e ↦ (below i hi).ne' (h₁ e)⟩
    obtain ⟨b,hb,fresh⟩ := insert_height s (z m) w (hz m) hw B ends interior hε
    let v := shiftedHeight (z m) b
    let E (i : ι) := {t ∈ Icc (0 : ℝ) 1 | v t = w i t}
    have fin : (⋃ i ∈ s, E i).Finite := s.finite_toSet.biUnion (fun i hi ↦
      finite_crossings ((contDiff_shiftedHeight (hz m) b).differentiable (by decide))
        ((hw i).differentiable (by decide)) (fresh i hi).2)
    let A := Function.update a m b
    have old {i} (hi : i ∈ s) : shiftedHeight (z i) (A i) = w i := by
      rw [show A i = a i from Function.update_of_ne (below i hi).ne ..]
    have newm : shiftedHeight (z m) (A m) = v := by rw [show A m = b from Function.update_self ..]
    have prev {x y} (hx : x ∈ insert m s) (hy : y ∈ insert m s) (hxy : x < y) : x ∈ s :=
      (Finset.mem_insert.mp hx).resolve_left (fun e ↦ by
        subst x
        exact (Finset.mem_insert.mp hy).elim (fun e ↦ hxy.ne e.symm) (fun h ↦ hxy.asymm (below y h)))
    refine ⟨A,B ∪ fin.toFinset, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases e : i = m
      · simpa only [A,e,Function.update_self] using hb
      · simpa only [A,Function.update_of_ne e] using small i
    · intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · exact interior t h
      · obtain ⟨i,hi,ht,eq⟩ := mem_iUnion₂.mp (fin.mem_toFinset.mp h)
        rcases ht.1.eq_or_lt with e | lo
        · subst t; exact ((ends i hi).1 (by simpa only [v, shiftedHeight, zero, mul_zero, add_zero] using eq)).elim
        rcases ht.2.lt_or_eq with up | e
        · exact ⟨lo,up⟩
        · subst t; exact ((ends i hi).2 (by simpa only [v, shiftedHeight, one, mul_zero, add_zero] using eq)).elim
    · intro i hi j hj hij t ht eq
      dsimp only at eq ⊢
      have hi' := prev hi hj hij
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [old hi',newm] at eq ⊢
        exact ⟨Finset.mem_union_right _ (fin.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨i,hi',ht,eq.symm⟩)),
          ((fresh i hi').2 t ht eq.symm).symm⟩
      · rw [old hi',old hj'] at eq ⊢
        obtain ⟨mem,ne⟩ := reg i hi' j hj' hij t ht eq
        exact ⟨Finset.mem_union_left _ mem,ne⟩
    · intro i hi j hj hij k hk l hl hkl t ht e₁ e₂
      have hi' := prev hi hj hij
      have hk' := prev hk hl hkl
      dsimp only at e₁ e₂
      rw [old hi'] at e₁
      rw [old hk'] at e₂
      rcases Finset.mem_insert.mp hj with rfl | hj' <;> rcases Finset.mem_insert.mp hl with rfl | hl'
      · rw [newm] at e₁ e₂
        suffices i = k by rw [this]
        by_contra ne
        have eq := e₁.trans e₂.symm
        have mem := (lt_or_gt_of_ne ne).elim (fun h ↦ (reg i hi' k hk' h t ht eq).1)
          (fun h ↦ (reg k hk' i hi' h t ht eq.symm).1)
        exact (fresh i hi').1 t mem e₁.symm
      · rw [newm] at e₁
        rw [old hl'] at e₂
        exact ((fresh i hi').1 t (reg k hk' l hl' hkl t ht e₂).1 e₁.symm).elim
      · rw [old hj'] at e₁
        rw [newm] at e₂
        exact ((fresh k hk').1 t (reg i hi' j hj' hij t ht e₁).1 e₂.symm).elim
      · rw [old hj'] at e₁
        rw [old hl'] at e₂
        exact unique i hi' j hj' hij k hk' l hl' hkl t ht e₁ e₂

/-- Arbitrarily small endpoint-preserving changes of finitely many center-height tracks
give finitely many coincidence times. At each such time exactly one unordered pair meets
and its two height velocities are distinct. -/
theorem exists_simple_center_exchanges {n : ℕ} (z : Fin n → ℝ → ℝ)
    (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (h₀ : Function.Injective fun i ↦ z i 0) (h₁ : Function.Injective fun i ↦ z i 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Fin n → ℝ) (B : Finset ℝ), (∀ i, |a i| < ε) ∧
      let w i := shiftedHeight (z i) (a i)
      (∀ t, t ∈ B ↔ t ∈ Icc (0 : ℝ) 1 ∧ ¬ Function.Injective (fun i ↦ w i t)) ∧
      ∀ t ∈ B, t ∈ Ioo (0 : ℝ) 1 ∧ ∃ p : Fin n × Fin n,
        p.1 < p.2 ∧ w p.1 t = w p.2 t ∧ deriv (w p.1) t ≠ deriv (w p.2) t ∧
          ∀ q : Fin n × Fin n, q.1 < q.2 → w q.1 t = w q.2 t → q = p := by
  classical
  obtain ⟨a,S,small,interior,reg,unique⟩ := exists_shifted_tracks z hz h₀ h₁ hε Finset.univ
  let w i := shiftedHeight (z i) (a i)
  let P (t : ℝ) := ¬ Function.Injective (fun i ↦ w i t)
  have pair {t} (h : P t) : ∃ i j, i < j ∧ w i t = w j t := by
    obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp h
    exact (lt_or_gt_of_ne ne).elim (fun lt ↦ ⟨i,j,lt,e⟩) (fun gt ↦ ⟨j,i,gt,e.symm⟩)
  refine ⟨a,S.filter P,small, ?_, ?_⟩
  · intro t
    rw [Finset.mem_filter]
    constructor
    · exact fun h ↦ ⟨Ioo_subset_Icc_self (interior _ h.1), h.2⟩
    · rintro ⟨ht,h⟩
      obtain ⟨i,j,lt,eq⟩ := pair h
      exact ⟨(reg i (by simp) j (by simp) lt t ht eq).1,h⟩
  · intro t ht
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp ht
    have it := interior t mem
    have ht' := Ioo_subset_Icc_self it
    obtain ⟨i,j,lt,e⟩ := pair h
    exact ⟨it, (i,j), lt, e, (reg i (by simp) j (by simp) lt t ht' e).2,
      fun ⟨k,l⟩ h eq ↦ unique k (by simp) l (by simp) h i (by simp) j (by simp) lt t ht' eq e⟩

/-- A simple coincidence in an interval where two height tracks have no other coincidence
reverses their order between the two regular samples. -/
theorem height_order_reversed_of_simple_coincidence {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) {a b c : ℝ} (hc : c ∈ Ioo a b)
    (cross : f c = g c) (simple : deriv f c ≠ deriv g c)
    (unique : ∀ t ∈ Icc a b, f t = g t → t = c) : f a < g a ↔ g b < f b := by
  let h (t : ℝ) := f t - g t
  have hh : Continuous h := hf.continuous.sub hg.continuous
  have z : h c = 0 := sub_eq_zero.mpr cross
  have no {t} (ht : t ∈ Icc a b) (hz : h t = 0) : t = c := unique t ht (sub_eq_zero.mp hz)
  have nz : deriv h c ≠ 0 := by
    rw [show deriv h c = _ from deriv_sub (hf c) (hg c)]
    exact sub_ne_zero.mpr simple
  have arc {k : ℝ → ℝ} (hk : Continuous k) (za : 0 < k a) (zb : 0 < k b)
      (single : ∀ t ∈ Icc a b, k t = 0 → t = c) : ∀ t ∈ Icc a b, 0 ≤ k t := by
    intro t ht
    by_contra! neg
    obtain ⟨u,hu,hzu⟩ := intermediate_value_Icc' ht.1 hk.continuousOn
      (show (0 : ℝ) ∈ Icc (k t) (k a) from ⟨neg.le,za.le⟩)
    obtain ⟨v,hv,hzv⟩ := intermediate_value_Icc ht.2 hk.continuousOn
      (show (0 : ℝ) ∈ Icc (k t) (k b) from ⟨neg.le,zb.le⟩)
    have eu := single u ⟨hu.1,hu.2.trans ht.2⟩ hzu
    have ev := single v ⟨ht.1.trans hv.1,hv.2⟩ hzv
    have et : t = u := le_antisymm (hv.1.trans_eq (ev.trans eu.symm)) hu.2
    exact neg.ne (et ▸ hzu)
  have a_ne : h a ≠ 0 := fun e ↦ hc.1.ne (no (left_mem_Icc.mpr (hc.1.trans hc.2).le) e)
  have b_ne : h b ≠ 0 := fun e ↦ hc.2.ne' (no (right_mem_Icc.mpr (hc.1.trans hc.2).le) e)
  change f a < g a ↔ g b < f b
  rw [← sub_neg (a := f a), ← sub_pos (a := f b)]
  change h a < 0 ↔ 0 < h b
  constructor
  · intro ha
    by_contra! hb
    have nonneg := arc hh.neg (neg_pos.mpr ha) (neg_pos.mpr (lt_of_le_of_ne hb b_ne))
      (fun t ht he ↦ no ht (neg_eq_zero.mp he))
    apply nz
    apply IsLocalMax.deriv_eq_zero
    filter_upwards [Icc_mem_nhds hc.1 hc.2] with t ht
    exact (neg_nonneg.mp (nonneg t ht)).trans_eq z.symm
  · intro hb
    by_contra! ha
    have nonneg := arc hh (lt_of_le_of_ne ha a_ne.symm) hb (fun _ ht he ↦ no ht he)
    apply nz
    apply IsLocalMin.deriv_eq_zero
    filter_upwards [Icc_mem_nhds hc.1 hc.2] with t ht
    exact z.le.trans (nonneg t ht)

/-- Pairs whose heights stay distinct throughout a closed interval retain their order. -/
theorem height_order_iff_of_no_coincidence {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (apart : ∀ t ∈ Icc a b, f t ≠ g t) : f a < g a ↔ f b < g b := by
  let h (t : ℝ) := f t - g t
  have hh : Continuous h := hf.sub hg
  constructor
  · intro ha
    by_contra! hb
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hab hh.continuousOn
      (show (0 : ℝ) ∈ Icc (h a) (h b) from ⟨(sub_neg.mpr ha).le,sub_nonneg.mpr hb⟩)
    exact apart t ht (sub_eq_zero.mp eq)
  · intro hb
    by_contra! ha
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' hab hh.continuousOn
      (show (0 : ℝ) ∈ Icc (h b) (h a) from ⟨(sub_neg.mpr hb).le,sub_nonneg.mpr ha⟩)
    exact apart t ht (sub_eq_zero.mp eq)

end

end Turaev94.RibbonGraphs.StandardProjection
