/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightPieces
import Turaev94.RibbonGraphs.CategoryProofs.HeightIsotopy
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving marked heights inside the slab

Two increasing changes of coordinate carry the source and target marks to
the same height. Their relative change is the identity outside the specified
window. Convex interpolation gives a smooth isotopy fixing both collars.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightShift

open Set Filter Function
open scoped ContDiff

private theorem exists_expansion {l p q r : ℝ} (hp : p ∈ Ioo l r) (hq : q ∈ Ioo l r) :
    ∃ F : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ F ∧ (∀ z, 0 < deriv F z) ∧ F p = p + q - l ∧
      (∀ z ≤ l, F z = z) ∧ ∀ z ≥ r, F z = z + (r-l) := by
  let g (z : ℝ) := (q-l) * rise l p z + (r-q) * rise p r z
  have smooth : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (smooth_rise l p)).add (contDiff_const.mul (smooth_rise p r))
  have mono_rise {a b : ℝ} (h : a < b) : Monotone (rise a b) :=
    fun _ _ le ↦ Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right le _) (sub_pos.mpr h).le)
  have mono : Monotone g := fun _ _ h ↦ add_le_add
    (mul_le_mul_of_nonneg_left (mono_rise hp.1 h) (sub_nonneg.mpr hq.1.le))
    (mul_le_mul_of_nonneg_left (mono_rise hp.2 h) (sub_nonneg.mpr hq.2.le))
  let f (z : ℝ) := z + g z
  have sf : ContDiff ℝ ∞ f := contDiff_id.add smooth
  have speed (z : ℝ) : 0 < deriv f z := by
    have hd := (hasDerivAt_id z).add ((smooth.differentiable (by decide) z).hasDerivAt)
    exact hd.deriv.symm ▸ add_pos_of_pos_of_nonneg zero_lt_one mono.deriv_nonneg
  have low (z : ℝ) (hz : z ≤ l) : f z = z := by
    simp only [f, g, rise_zero hp.1 hz, rise_zero hp.2 (hz.trans hp.1.le), mul_zero, add_zero]
  have high (z : ℝ) (hz : r ≤ z) : f z = z + (r-l) := by
    dsimp only [f, g]
    rw [rise_one hp.1 (hp.2.le.trans hz), rise_one hp.2 hz]
    ring
  have onto : Surjective f := by
    intro y
    let a := min l y
    let b := max r (y-(r-l))
    have hab : a ≤ b := (min_le_left ..).trans ((hp.1.trans hp.2).le.trans (le_max_left ..))
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab sf.continuous.continuousOn
      (show y ∈ Icc (f a) (f b) by
        rw [low a (min_le_left ..), high b (le_max_left ..)]
        exact ⟨min_le_right .., (sub_le_iff_le_add).mp (le_max_right ..)⟩)
    exact ⟨z,hz⟩
  let F := (StrictMono.orderIsoOfSurjective f (strictMono_of_deriv_pos speed) onto).toHomeomorph
  refine ⟨F, sf, speed, ?_, low, high⟩
  change p + g p = _
  rw [show g p = q-l by simp only [g, rise_one hp.1 le_rfl, rise_zero hp.2 le_rfl,
    mul_one, mul_zero, add_zero]]
  ring

private theorem exists_deformation_of_height {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (speed : ∀ z, 0 < deriv f z) {l r : ℝ} (hl : 0 < l) (hr : r < 1)
    (fixed : ∀ z, z ≤ l ∨ r ≤ z → f z = z) :
    ∃ I : Deformation, I.heightMap = f := by
  let w := Real.smoothTransition
  let h (p : ℝ × ℝ) := (1-w p.1)*p.2 + w p.1*f p.2
  have sw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff
  have sh : ContDiff ℝ ∞ h :=
    ((contDiff_const.sub (sw.comp contDiff_fst)).mul contDiff_snd).add
      ((sw.comp contDiff_fst).mul (sf.comp contDiff_snd))
  have pos (t z : ℝ) : 0 < deriv (fun x ↦ h (t,x)) z := by
    have hd := ((hasDerivAt_id z).const_mul (1-w t)).add
      (((sf.differentiable (by decide) z).hasDerivAt).const_mul (w t))
    rw [show deriv (fun x ↦ h (t,x)) z = _ from hd.deriv, mul_one]
    rcases (Real.smoothTransition.nonneg t).eq_or_lt with he | ht
    · change 0 = w t at he
      rw [← he, sub_zero, zero_mul, add_zero]
      exact zero_lt_one
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one t))
        (mul_pos ht (speed z))
  have off (t z : ℝ) (hz : z ≤ l ∨ r ≤ z) : h (t,z) = z := by
    dsimp only [h]
    rw [fixed z hz]
    ring
  have onto (t : ℝ) : Surjective fun z ↦ h (t,z) := by
    intro z
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc
      ((min_le_right l z).trans (le_max_right r z))
      (sh.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show z ∈ Icc (h (t,min l z)) (h (t,max r z)) by
        rw [off _ _ (.inl (min_le_left ..)), off _ _ (.inr (le_max_left ..))]
        exact ⟨min_le_right .., le_max_right ..⟩)
    exact ⟨x,hx⟩
  obtain ⟨J, move⟩ := RibbonGraphs.exists_height_isotopy h sh pos onto
    (fun z ↦ by simp [h,w]) (fun t ↦ off t 0 (.inl hl.le)) (fun t ↦ off t 1 (.inr hr.le))
  have ep (p : Space) : J.endpoint p = (p.1,p.2.1,f p.2.2) := by
    simp only [AmbientIsotopy.endpoint, move, h, w, Real.smoothTransition.one_of_one_le le_rfl,
      sub_self, zero_mul, one_mul, zero_add]
  have coll : J.Collared := by
    refine ⟨min l (1-r), lt_min hl (sub_pos.mpr hr), fun p hp ↦ ?_⟩
    rw [ep, fixed]
    exact hp.imp (fun h ↦ h.le.trans (min_le_left ..))
        (fun h ↦ by linarith only [h, min_le_right l (1-r)])
  exact ⟨⟨J,f,sf,speed,ep,coll,fun t p ↦ by rw [move,move]⟩,rfl⟩

/-- Move one height to another by a smooth change supported inside the given window. -/
theorem exists_deformation_at_height {l a b r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) :
    ∃ I : Deformation, I.heightMap a = b ∧ ∀ z, z ≤ l ∨ r ≤ z → I.heightMap z = z := by
  obtain ⟨lo, hlo, hsmall⟩ := exists_between (lt_min ha.1 hb.1)
  obtain ⟨hi, hlarge, hhi⟩ := exists_between (max_lt ha.2 hb.2)
  have a_mem : a ∈ Ioo lo hi := ⟨(lt_min_iff.mp hsmall).1, (max_lt_iff.mp hlarge).1⟩
  have b_mem : b ∈ Ioo lo hi := ⟨(lt_min_iff.mp hsmall).2, (max_lt_iff.mp hlarge).2⟩
  obtain ⟨A, sA, dA, atA, lowA, highA⟩ := exists_expansion a_mem b_mem
  obtain ⟨B, sB, dB, atB, lowB, highB⟩ := exists_expansion b_mem a_mem
  let f := B.symm ∘ A
  have hasB (x : ℝ) := (sB.differentiable (by decide) x).hasDerivAt
  have inv := B.contDiff_symm_deriv (fun x ↦ (dB x).ne') hasB sB
  have speed (z : ℝ) : 0 < deriv f z := by
    have hd := HasDerivAt.of_local_left_inverse (B.symm.continuous.continuousAt (x := A z))
      (hasB (B.symm (A z))) (dB _).ne' (Eventually.of_forall B.apply_symm_apply)
    rw [show deriv f z = _ from (hd.comp z ((sA.differentiable (by decide) z).hasDerivAt)).deriv]
    exact mul_pos (inv_pos.mpr (dB _)) (dA z)
  have fixed (z : ℝ) (hz : z ≤ lo ∨ hi ≤ z) : f z = z := by
    apply B.injective
    change B (B.symm (A z)) = B z
    rw [B.apply_symm_apply]
    exact hz.elim (fun h ↦ (lowA z h).trans (lowB z h).symm)
      (fun h ↦ (highA z h).trans (highB z h).symm)
  obtain ⟨I, hI⟩ := exists_deformation_of_height (inv.comp sA) speed
    (hl.trans_lt hlo) (hhi.trans_le hr) fixed
  refine ⟨I, ?_, fun z hz ↦ hI ▸ fixed z (hz.imp
    (fun h ↦ h.trans hlo.le) (fun h ↦ hhi.le.trans h))⟩
  rw [hI]
  change B.symm (A a) = b
  apply B.injective
  rw [B.apply_symm_apply, atA, atB, add_comm a b]

/-- Compose two successive height normalizations of a sliced surface. -/
def Deformation.trans (I J : Deformation) : Deformation where
  toAmbientIsotopy := I.toAmbientIsotopy.trans J.toAmbientIsotopy
  heightMap := J.heightMap ∘ I.heightMap
  smooth_heightMap := J.smooth_heightMap.comp I.smooth_heightMap
  speed z := by
    rw [deriv_comp _ (J.smooth_heightMap.differentiable (by decide) _)
      (I.smooth_heightMap.differentiable (by decide) _)]
    exact mul_pos (J.speed _) (I.speed _)
  endpoint_eq p := by
    change J.endpoint (I.endpoint p) = _
    rw [I.endpoint_eq, J.endpoint_eq]
    rfl
  collared := by
    obtain ⟨a, ha, h⟩ := I.collared
    obtain ⟨b, hb, k⟩ := J.collared
    refine ⟨min a b, lt_min ha hb, fun p hp ↦ ?_⟩
    change J.endpoint (I.endpoint p) = p
    have off {x : ℝ} (hx : min a b ≤ x) : p.2.2 < x ∨ 1-x < p.2.2 :=
      hp.imp (fun hz ↦ hz.trans_le hx) (fun hz ↦ (sub_le_sub_left hx 1).trans_lt hz)
    rw [h p (off (min_le_left ..)), k p (off (min_le_right ..))]
  fiberwise t p := by
    change J.forward (t,I.forward (t,p)) =
      (p.1,p.2.1,(J.forward (t,I.forward (t,(0,0,p.2.2)))).2.2)
    have atOrigin := I.fiberwise t (0,0,p.2.2)
    conv_lhs => rw [I.fiberwise t p, J.fiberwise]
    conv_rhs => rw [atOrigin]


/-- Match two increasing lists of interior heights, fixing the complement of their window. -/
theorem exists_deformation_matching_heights {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    {xs ys : List ℝ} (len : xs.length = ys.length)
    (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·))
    (hx : ∀ x ∈ xs, x ∈ Ioo l r) (hy : ∀ y ∈ ys, y ∈ Ioo l r) :
    ∃ I : Deformation, xs.map I.heightMap = ys ∧
      ∀ z, z ≤ l ∨ r ≤ z → I.heightMap z = z := by
  generalize hn : xs.length = n
  induction n generalizing l xs ys with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp hn
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp len.symm
    let I : Deformation := ⟨AmbientIsotopy.refl, id, contDiff_id,
      fun z ↦ (hasDerivAt_id z).deriv.symm ▸ zero_lt_one, fun _ ↦ rfl,
      ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact ⟨I,rfl,fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    cases ys with
    | nil => cases len
    | cons y ys =>
      have xmem := hx x List.mem_cons_self
      have ymem := hy y List.mem_cons_self
      obtain ⟨I, move, fixed⟩ := exists_deformation_at_height hl hr xmem ymem
      have mono := strictMono_of_deriv_pos I.speed
      have fr := fixed r (.inr le_rfl)
      have after : ∀ z ∈ xs.map I.heightMap, z ∈ Ioo y r := by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
        exact ⟨move ▸ mono ((List.pairwise_cons.mp sx).1 z hz),
          fr ▸ mono (hx z (List.mem_cons_of_mem _ hz)).2⟩
      have next : ∀ z ∈ ys, z ∈ Ioo y r := fun z hz ↦
        ⟨(List.pairwise_cons.mp sy).1 z hz, (hy z (List.mem_cons_of_mem _ hz)).2⟩
      -- Match the tail in the smaller window above the first target mark.
      have sorted : (xs.map I.heightMap).Pairwise (· < ·) :=
        List.pairwise_map.mpr ((List.pairwise_cons.mp sx).2.imp (fun h ↦ mono h))
      obtain ⟨J, tail, fixedJ⟩ := ih (xs := xs.map I.heightMap) (ys := ys)
        (hl.trans ymem.1.le) (by simpa only [List.length_cons, List.length_map, Nat.succ.injEq] using len)
        sorted (List.pairwise_cons.mp sy).2 after next
        (by simpa only [List.length_cons, List.length_map, Nat.succ.injEq] using hn)
      exact ⟨I.trans J, by simp only [List.map_cons, Deformation.trans, Function.comp_apply,
        move, fixedJ y (.inl le_rfl), ← List.map_map, tail],
        fun z hz ↦ by
          change J.heightMap (I.heightMap z) = z
          rw [fixed z hz]
          exact fixedJ z (hz.imp (fun h ↦ h.trans ymem.1.le) id)⟩

end Turaev94.RibbonGraphs.HeightShift
