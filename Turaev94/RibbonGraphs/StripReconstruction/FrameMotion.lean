/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.StripReconstruction.IntervalMotion
import Turaev94.RibbonGraphs.Juxtaposition
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Moving a flat coupon to a prescribed frame

An increasing vertical motion matches the heights of both bases. A
height-dependent affine motion parallel to the boundary planes independently
matches the width, horizontal position and depth. Near the occupied levels
the depth displacement is constant, preserving the depth component of every
transverse vector.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open Set Filter LateralPlacement
open scoped ContDiff Topology

noncomputable section

private def across (d k a b τ : ℝ) (p : Space) : Space :=
  let w := τ * profile d p.2.2
  (Real.exp (w*k)*p.1 + w*a, p.2.1 + w*b, p.2.2)

private def acrossInv (d k a b τ : ℝ) (p : Space) : Space :=
  let w := τ * profile d p.2.2
  (Real.exp (-(w*k))*(p.1 - w*a), p.2.1 - w*b, p.2.2)

private def acrossIsotopy (d k a b : ℝ) (hd : 0 < d) : AmbientIsotopy where
  forward p := across d k a b p.1 p.2
  backward p := acrossInv d k a b p.1 p.2
  smooth := by unfold across profile; fun_prop
  smooth_inv := by unfold acrossInv profile; fun_prop
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv τ _ p _ := by
    simp only [across, acrossInv, add_sub_cancel_right, ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  right_inv τ _ p _ := by
    simp only [across, acrossInv, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul, sub_add_cancel]
  start p _ := by simp [across]
  fixed τ _ p hp := by
    have hz : profile d p.2.2 = 0 := hp.elim
      (fun e ↦ profile_lower hd (by rw [e]; linarith))
      (fun e ↦ profile_upper hd (by rw [e]; linarith))
    simp [across, hz]

/-- A relative isotopy between two interior flat frames. On the first frame's
slab the endpoint has affine horizontal coordinate, translates depth, and
maps the two base levels by an increasing change of height. -/
theorem exists_isotopy_to_frame (F H : CouponFrame) (hF : 0 < F.bottom ∧ F.top < 1)
    (hH : 0 < H.bottom ∧ H.top < 1) :
    ∃ (I : AmbientIsotopy) (f : ℝ → ℝ) (scale : ℝ), Continuous f ∧ StrictMono f ∧
      f F.bottom = H.bottom ∧ f F.top = H.top ∧ 0 < scale ∧
      scale*(F.right-F.left) = H.right-H.left ∧
      ∀ p : Space, p.2.2 ∈ Icc F.bottom F.top →
        I.endpoint p = (H.left + scale*(p.1-F.left), p.2.1 + (H.depth-F.depth), f p.2.2) ∧
        ∀ v : Space, (fderiv ℝ I.endpoint p v).2.1 = v.2.1 := by
  obtain ⟨J, f, cf, mf, flo, fhi, fj⟩ := exists_height_isotopy_of_intervals
    hF.1 F.height_pos hF.2 hH.1 H.height_pos hH.2
  let d := min F.bottom (1-F.top) / 2
  have hd : 0 < d := half_pos (lt_min hF.1 (sub_pos.mpr hF.2))
  have hd₁ : d < F.bottom := (half_lt_self (lt_min hF.1 (sub_pos.mpr hF.2))).trans_le (min_le_left ..)
  have hd₂ : F.top < 1-d := by
    have := (half_lt_self (lt_min hF.1 (sub_pos.mpr hF.2))).trans_le (min_le_right ..)
    dsimp only [d]; linarith only [this]
  let k := (H.right-H.left)/(F.right-F.left)
  have hk : 0 < k := div_pos (sub_pos.mpr H.width_pos) (sub_pos.mpr F.width_pos)
  let B := acrossIsotopy d (Real.log k) (H.left-k*F.left) (H.depth-F.depth) hd
  let I := B.trans J
  have map (p : Space) (hz : d ≤ p.2.2 ∧ p.2.2 ≤ 1-d) :
      I.endpoint p = (H.left+k*(p.1-F.left), p.2.1+(H.depth-F.depth), f p.2.2) := by
    change J.endpoint (across d _ _ _ 1 p) = _
    rw [fj]
    simp only [across, profile_middle hd hz.1 hz.2, one_mul, Real.exp_log hk]
    exact Prod.ext (by ring) rfl
  refine ⟨I, f, k, cf, mf, flo, fhi, hk, div_mul_cancel₀ _ (sub_pos.mpr F.width_pos).ne',
    fun p hp ↦ ⟨map p ⟨hd₁.le.trans hp.1, hp.2.trans hd₂.le⟩, ?_⟩⟩
  let y := transverseCoord
  have close : y ∘ I.endpoint =ᶠ[𝓝 p] fun q ↦ y q + (H.depth-F.depth) := by
    have hz := (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (hd₁.trans_le hp.1) (hp.2.trans_lt hd₂))
    filter_upwards [hz] with q hq
    exact congrArg (fun x : Space ↦ x.2.1) (map q ⟨hq.1.le, hq.2.le⟩)
  have h₁ := y.hasFDerivAt.comp p (I.differentiable_endpoint p).hasFDerivAt
  have h₂ := y.hasFDerivAt.add_const (H.depth-F.depth) (x := p)
  exact fun v ↦ DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq close)) v

end

end Turaev94.RibbonGraphs.CouponFrame
