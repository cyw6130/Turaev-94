/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition
public import Turaev94.RibbonGraphs.CategoryLaws.LocalizedIsotopy
import Mathlib.Tactic.FunProp

/-!
# Separating whole tracks by a lateral placement

Compactness gives one horizontal displacement for every time in the two
motions. The free boundary intervals already satisfy the strict separation
inequalities, so the additional displacement vanishes in both collars.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped ContDiff

private theorem exists_collar_displacement {K : Set Space} (hk : IsCompact K)
    (inside : K ⊆ slab) (f : Space → ℝ) (hf : Continuous f)
    (boundary : ∀ p ∈ K, p.2.2 = 0 ∨ p.2.2 = 1 → f p < 0) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ z, 0 ≤ a z) ∧ (∃ d > 0, (∀ z ∈ Icc 0 d, a z = 0) ∧
      ∀ z ∈ Icc (1-d) 1, a z = 0) ∧ ∀ p ∈ K, f p < a p.2.2 := by
  let B := K ∩ {p | 0 ≤ f p}
  have hB : IsCompact B := hk.inter_right (isClosed_le continuous_const hf)
  let g (p : Space) := min p.2.2 (1-p.2.2)
  have hg : Continuous g := continuous_snd.snd.min (continuous_const.sub continuous_snd.snd)
  have pos (p : Space) (hp : p ∈ B) : 0 < g p := by
    have hs := inside hp.1
    have hn : ¬ (p.2.2 = 0 ∨ p.2.2 = 1) := fun h ↦ hp.2.not_gt (boundary p hp.1 h)
    exact lt_min (lt_of_le_of_ne hs.1 (fun h ↦ hn (.inl h.symm)))
      (sub_pos.mpr (lt_of_le_of_ne hs.2 (fun h ↦ hn (.inr h))))
  obtain ⟨d,hd,hmin⟩ := hB.exists_forall_le' hg.continuousOn pos
  obtain ⟨M,hM⟩ := hk.bddAbove_image hf.continuousOn
  let N := max M 0 + 1
  have hN : 0 ≤ N := by dsimp [N]; linarith [le_max_right M 0]
  refine ⟨fun z ↦ N * LateralPlacement.profile d z, ?_, (fun z ↦ mul_nonneg hN (LateralPlacement.profile_nonneg d z)), ⟨d/2,half_pos hd,?_,?_⟩,?_⟩
  · unfold LateralPlacement.profile
    fun_prop
  · exact fun z hz ↦ by simp only [LateralPlacement.profile_lower hd hz.2,mul_zero]
  · exact fun z hz ↦ by simp only [LateralPlacement.profile_upper hd hz.1,mul_zero]
  · intro p hp
    change f p < N * LateralPlacement.profile d p.2.2
    by_cases h : 0 ≤ f p
    · have dep := hmin p (show p ∈ B from ⟨hp,h⟩)
      have lo := dep.trans (min_le_left ..)
      have hi := dep.trans (min_le_right ..)
      rw [LateralPlacement.profile_middle hd lo (by linarith),mul_one]
      have upper := hM (mem_image_of_mem f hp)
      dsimp [N]
      linarith [le_max_left M 0]
    · exact (lt_of_not_ge h).trans_le (mul_nonneg hN (LateralPlacement.profile_nonneg ..))

namespace AmbientIsotopy

theorem track_subset_slab (I : AmbientIsotopy) {K : Set Space} (hK : K ⊆ slab) : I.track K ⊆ slab := by
  rintro _ ⟨⟨t,p⟩,⟨ht,hp⟩,rfl⟩
  exact I.maps_slab t ht (hK hp)

theorem mem_of_mem_track_boundary (I : AmbientIsotopy) {K : Set Space} (inside : K ⊆ slab)
    {p : Space} (hp : p ∈ I.track K) (hz : p.2.2 = 0 ∨ p.2.2 = 1) : p ∈ K := by
  obtain ⟨⟨t,q⟩,⟨ht,hq⟩,he⟩ := hp
  have inv := I.left_inv t ht q (inside hq)
  rw [he] at inv
  exact (I.symm.fixed t ht p hz).symm.trans inv ▸ hq

end AmbientIsotopy

/-- Place both initial surfaces so that their full ambient tracks stay on opposite sides of the
divider. The same shears therefore also place the two endpoint surfaces. -/
theorem exists_track_placement (G : RibbonSurface k l) (H : RibbonSurface k' l')
    (I J : AmbientIsotopy) : ∃ P : LateralPlacement G H,
    (∀ z, P.leftShift z ≤ 0) ∧ (∀ z, boundaryOffset k l z ≤ P.rightShift z) ∧
    (∀ p ∈ I.track G.support, (lateralShift P.leftShift p).1 < boundaryOffset k l p.2.2 + 1/2) ∧
    ∀ p ∈ J.track H.support, boundaryOffset k l p.2.2 + 1/2 < (lateralShift P.rightShift p).1 := by
  let off := boundaryOffset k l
  have smooth := contDiff_boundaryOffset k l
  have inG : G.support ⊆ slab := fun p hp ↦ G.in_slab p hp
  have inH : H.support ⊆ slab := fun p hp ↦ H.in_slab p hp
  obtain ⟨a,ha,na,⟨d,hd,alo,ahi⟩,left⟩ := exists_collar_displacement (I.isCompact_track G.isCompact)
    (I.track_subset_slab inG) (fun p ↦ p.1 - (off p.2.2 + 1/2))
    (continuous_fst.sub ((smooth.continuous.comp continuous_snd.snd).add continuous_const)) (by
      rintro ⟨x,y,z⟩ hp hz
      have h := I.mem_of_mem_track_boundary inG hp hz
      rcases hz with rfl | rfl
      · obtain ⟨i,hi⟩ := (G.mem_bottom_iff x y).mp h
        rw [show off 0 = k from boundaryOffset_lower k l (by norm_num)]
        exact sub_neg.mpr (LateralPlacement.standardInterval_bounds i hi).2
      · obtain ⟨i,hi⟩ := (G.mem_top_iff x y).mp h
        rw [show off 1 = l from boundaryOffset_upper k l (by norm_num)]
        exact sub_neg.mpr (LateralPlacement.standardInterval_bounds i hi).2)
  obtain ⟨b,hb,nb,⟨c,hc,blo,bhi⟩,right⟩ := exists_collar_displacement (J.isCompact_track H.isCompact)
    (J.track_subset_slab inH) (fun p ↦ 1/2 - p.1) (continuous_const.sub continuous_fst) (by
      rintro ⟨x,y,z⟩ hp hz
      have h := J.mem_of_mem_track_boundary inH hp hz
      rcases hz with rfl | rfl
      · obtain ⟨i,hi⟩ := (H.mem_bottom_iff x y).mp h
        exact sub_neg.mpr (LateralPlacement.standardInterval_bounds i hi).1
      · obtain ⟨i,hi⟩ := (H.mem_top_iff x y).mp h
        exact sub_neg.mpr (LateralPlacement.standardInterval_bounds i hi).1)
  have lhs (p : Space) (hp : p ∈ I.track G.support) : p.1 + -a p.2.2 < off p.2.2 + 1/2 := by linarith [left p hp]
  have rhs (p : Space) (hp : p ∈ J.track H.support) : off p.2.2 + 1/2 < p.1 + (off p.2.2 + b p.2.2) := by linarith [right p hp]
  have start (A : AmbientIsotopy) {K : Set Space} (inside : K ⊆ slab) : K ⊆ A.track K :=
    fun p hp ↦ ⟨(0,p),⟨⟨le_rfl,zero_le_one⟩,hp⟩,A.start p (inside hp)⟩
  refine ⟨{ leftShift := -a, rightShift := off + b, left_smooth := ha.neg, right_smooth := smooth.add hb,
            left_side := fun p hp ↦ lhs p (start I inG hp), right_side := fun p hp ↦ rhs p (start J inH hp),
            collars := ?_ },(fun z ↦ neg_nonpos.mpr (na z)),(fun z ↦ le_add_of_nonneg_right (nb z)),lhs,rhs⟩
  let w := min (min d c) (1/4)
  have wd : w ≤ d := (min_le_left ..).trans (min_le_left ..)
  have wc : w ≤ c := (min_le_left ..).trans (min_le_right ..)
  have wq : w ≤ 1/4 := min_le_right ..
  refine ⟨w,lt_min (lt_min hd hc) (by norm_num),?_,?_⟩
  · intro z hz
    simp only [Pi.neg_apply,Pi.add_apply,alo z ⟨hz.1,hz.2.trans wd⟩,neg_zero,
      blo z ⟨hz.1,hz.2.trans wc⟩,add_zero,off,boundaryOffset_lower k l (hz.2.trans wq),and_self]
  · intro z hz
    simp only [Pi.neg_apply,Pi.add_apply,ahi z ⟨by linarith [hz.1],hz.2⟩,neg_zero,
      bhi z ⟨by linarith [hz.1],hz.2⟩,add_zero,off,boundaryOffset_upper k l (z := z) (by linarith [hz.1]),and_self]

end Turaev94.RibbonGraphs

