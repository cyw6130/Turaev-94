/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies of increasing vertical coordinate changes

A smooth picture map fixing the abscissa and increasing strictly in height
can move a whole coupon interval. Interpolation stays invertible on every
vertical line. The implicit function theorem gives a jointly smooth inverse,
including at the two ends of the time interval.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

private theorem contDiff_vertical_inverse {f : (ℝ × ℝ) → ℝ → ℝ} (sm : ContDiff ℝ ∞ (uncurry f))
    (bij : ∀ b, Bijective (f b)) (pos : ∀ b z, 0 < deriv (f b) z) :
    ContDiff ℝ ∞ (fun v : (ℝ × ℝ) × ℝ ↦ invFun (f v.1) v.2) := by
  let g (v : (ℝ × ℝ) × ℝ) := invFun (f v.1) v.2
  let H (u : ((ℝ × ℝ) × ℝ) × ℝ) := f u.1.1 u.2 - u.1.2
  have smooth : ContDiff ℝ ∞ H := (sm.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd
  apply contDiff_iff_contDiffAt.mpr
  intro v
  let u := (v,g v)
  have h0 : H u = 0 := sub_eq_zero.mpr (rightInverse_invFun (bij v.1).surjective v.2)
  have cf : ContDiff ℝ ∞ (f v.1) := sm.comp (contDiff_const.prodMk contDiff_id)
  have hd : HasDerivAt (fun y ↦ H (v,y)) (deriv (f v.1) (g v)) (g v) :=
    ((cf.differentiable (by decide) (g v)).hasDerivAt).sub_const v.2
  let L := fderiv ℝ H u ∘L ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × ℝ) ℝ
  have partialDer : HasFDerivAt (fun y ↦ H (v,y)) L (g v) :=
    (smooth.differentiable (by decide) u).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
  have invert : L.IsInvertible := ⟨_,(partialDer.unique (hd.hasFDerivAt_equiv (pos ..).ne')).symm⟩
  have atU := smooth.contDiffAt (x := u)
  apply (atU.contDiffAt_implicitFunction (by decide) invert).congr_of_eventuallyEq
  filter_upwards [atU.eventually_apply_implicitFunction (by decide) invert] with b hb
  apply (bij b.1).injective
  exact (rightInverse_invFun (bij b.1).surjective b.2).trans (sub_eq_zero.mp (hb.trans h0)).symm

/-- Lift a smooth vertical change of picture coordinates to a collar-fixing
ambient isotopy, leaving depth and abscissa unchanged. -/
theorem exists_ambientIsotopy_of_increasing_height (h : ℝ → ℝ → ℝ)
    (sm : ContDiff ℝ ∞ (uncurry h)) (positive : ∀ x z, 0 < deriv (h x) z)
    {δ : ℝ} (hδ : 0 < δ) (off : ∀ x z, z ≤ δ ∨ 1-δ ≤ z → h x z = z) :
    ∃ I : AmbientIsotopy, I.FixesCollars ∧
      ∀ p : Space, I.endpoint p = (p.1,p.2.1,h p.1 p.2.2) := by
  let θ := Real.smoothTransition
  let f (b : ℝ × ℝ) (z : ℝ) := (1-θ b.1)*z + θ b.1*h b.2 z
  have smooth : ContDiff ℝ ∞ (uncurry f) :=
    (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst.fst)).mul contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst.fst).mul (sm.comp (contDiff_fst.snd.prodMk contDiff_snd))))
  have fix (b : ℝ × ℝ) (z : ℝ) (hz : z ≤ δ ∨ 1-δ ≤ z) : f b z = z := by
    dsimp only [f]
    rw [off b.2 z hz]
    ring
  have pos (b : ℝ × ℝ) (z : ℝ) : 0 < deriv (f b) z := by
    have dh : HasDerivAt (h b.2) (deriv (h b.2) z) z :=
      ((sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) z).hasDerivAt
    have df : HasDerivAt (f b) ((1-θ b.1)*1+θ b.1*deriv (h b.2) z) z :=
      ((hasDerivAt_id z).const_mul _).add (dh.const_mul _)
    rw [df.deriv]
    rcases (Real.smoothTransition.nonneg b.1).eq_or_lt with zero | hp
    · change 0 = θ b.1 at zero; rw [← zero]; norm_num
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) zero_le_one)
        (mul_pos hp (positive ..))
  have inc b : StrictMono (f b) := strictMono_of_deriv_pos (pos b)
  have bij b : Bijective (f b) := by
    refine ⟨(inc b).injective,fun z ↦ ?_⟩
    let a := min z δ
    let c := max z (1-δ)
    have hb : z ∈ Icc (f b a) (f b c) := by
      rw [fix _ _ (.inl (min_le_right ..)),fix _ _ (.inr (le_max_right ..))]
      exact ⟨min_le_left ..,le_max_left ..⟩
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc ((min_le_left z δ).trans (le_max_left z (1-δ)))
      ((smooth.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn) hb
    exact ⟨y,hy⟩
  let g (b : ℝ × ℝ) := invFun (f b)
  have inv b : LeftInverse (g b) (f b) := leftInverse_invFun (bij b).injective
  have right b : RightInverse (g b) (f b) := rightInverse_invFun (bij b).surjective
  have f0 b : f b 0 = 0 := fix _ _ (.inl hδ.le)
  have f1 b : f b 1 = 1 := fix _ _ (.inr (sub_le_self _ hδ.le))
  let I : AmbientIsotopy := {
    forward := fun p ↦ (p.2.1,p.2.2.1,f (p.1,p.2.1) p.2.2.2)
    backward := fun p ↦ (p.2.1,p.2.2.1,g (p.1,p.2.1) p.2.2.2)
    smooth := contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
      (smooth.comp ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd.snd)))
    smooth_inv := contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk ((contDiff_vertical_inverse smooth bij pos).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd.snd)))
    maps_slab := fun t _ p hp ↦ ⟨(f0 (t,p.1)) ▸ (inc _).monotone hp.1,
      (f1 (t,p.1)) ▸ (inc _).monotone hp.2⟩
    inv_maps_slab := fun t _ p hp ↦ by
      let b := (t,p.1)
      exact ⟨(inc b).le_iff_le.mp ((f0 b).trans_le (hp.1.trans_eq (right b _).symm)),
        (inc b).le_iff_le.mp ((right b _).trans_le (hp.2.trans_eq (f1 b).symm))⟩
    left_inv := fun _ _ _ _ ↦ Prod.ext rfl (Prod.ext rfl (inv _ _))
    right_inv := fun _ _ _ _ ↦ Prod.ext rfl (Prod.ext rfl (right _ _))
    start := fun p _ ↦ by simp [f,θ]
    fixed := fun _ _ p hp ↦ Prod.ext rfl (Prod.ext rfl (fix _ _ (hp.elim
      (fun eq ↦ Or.inl (eq.trans_le hδ.le)) (fun eq ↦ Or.inr ((sub_le_self _ hδ.le).trans_eq eq.symm))))) }
  have endpoint (p : Space) : I.endpoint p = (p.1,p.2.1,h p.1 p.2.2) := by
    change (_,_,f (1,p.1) p.2.2) = _
    simp [f,θ]
  exact ⟨I,⟨δ,hδ,fun p _ hp ↦ (endpoint p).trans (Prod.ext rfl (Prod.ext rfl (off _ _ hp)))⟩,endpoint⟩

end Turaev94.RibbonGraphs
