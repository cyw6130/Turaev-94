/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Turaev94.RibbonGraphs.CategoryLaws.IsotopyCutoff
import Turaev94.RibbonGraphs.CategoryLaws.SmallIsotopy
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Localizing an ambient isotopy along a compact track

On each short time interval the cutoff displacement is small in derivative.
Composing the corresponding diffeomorphisms realizes the prescribed endpoint
near the moving compact set and the identity near the stationary closed set.
The endpoint germs at the slab planes are relative to the slab.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

namespace AmbientIsotopy

/-- All positions traced by a set during an ambient isotopy. -/
def track (I : AmbientIsotopy) (K : Set Space) : Set Space := I.forward '' (Icc 0 1 ×ˢ K)

theorem isCompact_track (I : AmbientIsotopy) {K : Set Space} (hK : IsCompact K) :
    IsCompact (I.track K) := (isCompact_Icc.prod hK).image I.smooth.continuous

/-- Realize the same endpoint on a compact set while keeping a disjoint closed set stationary
at the endpoint. Both conclusions hold on neighborhoods, so they transport tangent vectors. -/
theorem exists_localized_motion (I : AmbientIsotopy) {K B : Set Space}
    (hK : IsCompact K) (hB : IsClosed B) (disjoint : Disjoint (I.track K) B) :
    ∃ J : AmbientIsotopy, (∀ p ∈ K, J.endpoint =ᶠ[𝓝[slab] p] fun x ↦ I.endpoint x) ∧
      (∀ p ∈ B, J.endpoint =ᶠ[𝓝 p] id) ∧ ∀ t p, p ∈ B → J.forward (t,p) = p := by
  obtain ⟨ρ,hρ,hc,moving,still⟩ := exists_smooth_track_cutoff (I.isCompact_track hK) hB disjoint
  obtain ⟨δ,hδ,bound⟩ := I.exists_cutoffDisplacement_bound hρ hc
  let A (t : ℝ) (x : Space) := I.forward (t,x)
  have next (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hd : dist t s < δ) :
      ∃ E : AmbientIsotopy, (∀ p ∈ K, E.endpoint ∘ A s =ᶠ[𝓝[slab] p] A t) ∧
        (∀ p ∈ B, E.endpoint =ᶠ[𝓝 p] id) ∧ ∀ t p, p ∈ B → E.forward (t,p) = p := by
    let f := I.cutoffDisplacement ρ s t
    have smooth : ContDiff ℝ ∞ f := (I.smooth_cutoffDisplacement hρ).comp
      ((contDiff_const (c := (s,t))).prodMk contDiff_id)
    have fixed (p : Space) (hp : p.2.2 = 0 ∨ p.2.2 = 1) : f p = 0 := by
      have inv := I.symm.fixed s hs p hp
      change I.backward (s,p) = p at inv
      simp [f, cutoffDisplacement, inv, I.fixed s hs p hp, I.fixed t ht p hp]
    obtain ⟨E,he,heFix⟩ := exists_ambientIsotopy_of_small_displacement f smooth (bound s hs t ht hd) fixed
    refine ⟨E,(fun p hp ↦ ?_),(fun p hp ↦ ?_),fun t p hp ↦ ?_⟩
    · have hm := moving (A s p) (mem_image_of_mem I.forward (show (s,p) ∈ Icc 0 1 ×ˢ K from ⟨hs,hp⟩))
      have cont : Continuous (A s) := I.smooth.continuous.comp (continuous_const.prodMk continuous_id)
      filter_upwards [(hm.comp_tendsto cont.continuousAt).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x hx hslab
      change ρ (A s x) = 1 at hx
      change E.endpoint (A s x) = A t x
      rw [he]
      change A s x + ρ (A s x) • (A t (I.backward (s,I.forward (s,x))) - A s (I.backward (s,I.forward (s,x)))) = _
      rw [hx,I.left_inv s hs x hslab,one_smul,add_sub_cancel]
    · filter_upwards [still p hp] with x hx
      simp [he,f,cutoffDisplacement,show ρ x = 0 from hx]
    · apply heFix
      simp [f,cutoffDisplacement,show ρ p = 0 from (still p hp).eq_of_nhds]
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have pos : (0 : ℝ) < N := (one_div_pos.mpr hδ).trans hN
  let time (n : ℕ) := (n : ℝ) / N
  have interval (n : ℕ) (hn : n ≤ N) : time n ∈ Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg n) pos.le,(div_le_one pos).mpr (by exact_mod_cast hn)⟩
  have step (n : ℕ) : dist (time (n+1)) (time n) < δ := by
    rw [Real.dist_eq,show time (n+1)-time n = 1/N by simp [time,add_div]]
    rw [abs_of_pos (one_div_pos.mpr pos),div_lt_iff₀ pos]
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hN
  have build (n : ℕ) (hn : n ≤ N) : ∃ J : AmbientIsotopy,
      (∀ p ∈ K, J.endpoint =ᶠ[𝓝[slab] p] A (time n)) ∧ (∀ p ∈ B, J.endpoint =ᶠ[𝓝 p] id) ∧ ∀ t p, p ∈ B → J.forward (t,p) = p := by
    induction n with
    | zero =>
      refine ⟨refl,(fun p _ ↦ ?_),(fun _ _ ↦ EventuallyEq.rfl),fun _ _ _ ↦ rfl⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      change x = I.forward (time 0,x)
      rw [show time 0 = 0 by simp [time], I.start x hx]
    | succ n ih =>
      obtain ⟨J,hJ,bJ,fixJ⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨E,hE,bE,fixE⟩ := next _ _ (interval n (Nat.le_of_succ_le hn)) (interval _ hn) (step n)
      exact ⟨J.trans E,fun p hp ↦ ((hJ p hp).fun_comp E.endpoint).trans (hE p hp),
        fun p hp ↦ ((bJ p hp).fun_comp E.endpoint).trans (bE p hp),fun t p hp ↦ by change E.forward (t,J.forward (t,p)) = p; rw [fixJ t p hp,fixE t p hp]⟩
  obtain ⟨J,hJ,hB',hfix⟩ := build N le_rfl
  rw [show time N = 1 from div_self pos.ne'] at hJ
  exact ⟨J,hJ,hB',hfix⟩

/-- Localizing a motion preserves the ambient differential along the compact set. -/
theorem exists_localized_endpoint (I : AmbientIsotopy) {K B : Set Space}
    (hK : IsCompact K) (hB : IsClosed B) (disjoint : Disjoint (I.track K) B) :
    ∃ J : AmbientIsotopy, (∀ p ∈ K, J.endpoint =ᶠ[𝓝[slab] p] fun x ↦ I.endpoint x) ∧
      ∀ p ∈ B, J.endpoint =ᶠ[𝓝 p] id := by
  obtain ⟨J,h,g,_⟩ := I.exists_localized_motion hK hB disjoint
  exact ⟨J,h,g⟩

/-- Relative endpoint agreement determines the full ambient differential on the closed slab. -/
theorem tangentEndpoint_eq_of_eventuallyEq {I J : AmbientIsotopy} {x : Space} (hx : x ∈ slab)
    (h : I.endpoint =ᶠ[𝓝[slab] x] J.endpoint) (v : Space) :
    I.tangentEndpoint (x,v) = J.tangentEndpoint (x,v) := by
  have unique : UniqueDiffOn ℝ slab := by
    have he : slab = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
      ext p
      simp only [slab,mem_prod,mem_univ,true_and,mem_ofPred_eq]
    rw [he]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)
  have hd := h.fderivWithin_eq (𝕜 := ℝ) (h.eq_of_nhdsWithin hx)
  rw [fderivWithin_eq_fderiv (unique x hx) (I.differentiable_endpoint x),
    fderivWithin_eq_fderiv (unique x hx) (J.differentiable_endpoint x)] at hd
  exact Prod.ext (h.eq_of_nhdsWithin hx) (DFunLike.congr_fun hd v)

end AmbientIsotopy

end Turaev94.RibbonGraphs

