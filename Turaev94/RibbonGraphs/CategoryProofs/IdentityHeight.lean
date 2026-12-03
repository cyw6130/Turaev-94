/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.HeightIsotopy
public import Turaev94.RibbonGraphs.Stacking
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp

/-!
# Height isotopies for the two identity laws

An increasing height map stretches a prescribed bottom collar and agrees
with upper-half compression above it. Reflecting the coordinate gives the
corresponding construction at the top. Both isotopies fix both planes.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

/-- Realize a smooth increasing diffeomorphism of height fixing zero and one by an
ambient isotopy. Convex interpolation is strictly increasing at every time. -/
theorem exists_height_isotopy_endpoint (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ z, 0 < deriv f z) (hsurj : Surjective f) (h₀ : f 0 = 0) (h₁ : f 1 = 1) :
    ∃ I : AmbientIsotopy, ∀ p : Space, I.endpoint p = (p.1,p.2.1,f p.2.2) := by
  let h (q : ℝ × ℝ) := (1 - Real.smoothTransition q.1) * q.2 + Real.smoothTransition q.1 * f q.2
  have hh : ContDiff ℝ ∞ h := by dsimp [h]; fun_prop
  have hd (t z : ℝ) : 0 < deriv (fun w ↦ h (t,w)) z := by
    have hderiv := ((hasDerivAt_id z).const_mul (1 - Real.smoothTransition t)).add
      (((hf.differentiable (by decide) z).hasDerivAt).const_mul (Real.smoothTransition t))
    rw [show deriv (fun w ↦ h (t,w)) z = _ from hderiv.deriv]
    have h₁ := Real.smoothTransition.le_one t
    have h₂ := Real.smoothTransition.nonneg t
    rcases eq_or_lt_of_le h₂ with he | he
    · rw [← he]
      norm_num
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) zero_le_one)
        (mul_pos he (hpos z))
  have surj (t : ℝ) : Surjective fun z ↦ h (t,z) := by
    intro y
    obtain ⟨w, hw⟩ := hsurj y
    let a := min w y
    let b := max w y
    have mono := (strictMono_of_deriv_pos hpos).monotone
    have ha : f a ≤ y := (mono (min_le_left ..)).trans_eq hw
    have hb : y ≤ f b := hw.symm.trans_le (mono (le_max_left ..))
    have ht := Real.smoothTransition.nonneg t
    have ht' := sub_nonneg.mpr (Real.smoothTransition.le_one t)
    have hlo : h (t,a) ≤ y := by
      dsimp only [h]
      calc
        _ ≤ (1 - Real.smoothTransition t)*y + Real.smoothTransition t*y :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_right ..) ht') (mul_le_mul_of_nonneg_left ha ht)
        _ = _ := by ring
    have hhi : y ≤ h (t,b) := by
      dsimp only [h]
      calc
        _ = (1 - Real.smoothTransition t)*y + Real.smoothTransition t*y := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) ht')
          (mul_le_mul_of_nonneg_left hb ht)
    have hc : Continuous (fun z ↦ h (t,z)) := hh.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc ((min_le_left ..).trans (le_max_left ..))
      hc.continuousOn (show y ∈ Icc (h (t,a)) (h (t,b)) from ⟨hlo,hhi⟩)
    exact ⟨x,hx⟩
  obtain ⟨I,hI⟩ := exists_height_isotopy h hh hd surj (fun z ↦ by simp [h])
    (fun t ↦ by simp [h,h₀]) (fun t ↦ by simp [h,h₁])
  exact ⟨I,fun p ↦ by simpa [AmbientIsotopy.endpoint, h] using hI 1 p⟩

/-- Stretch the bottom collar of width `d` while compressing its complement into the
upper half-slab by the exact affine map used in stacking. -/
theorem exists_bottom_collar_stretch {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ (I : AmbientIsotopy) (f : ℝ → ℝ), (∀ p : Space, I.endpoint p = (p.1,p.2.1,f p.2.2)) ∧
      StrictMono f ∧ Surjective f ∧ f 0 = 0 ∧ ∀ z, d ≤ z → f z = 1/2 + z/2 := by
  let f (z : ℝ) := (z + Real.smoothTransition (z/d))/2
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have pos (z : ℝ) : 0 < deriv f z := by
    have ht : Monotone fun z : ℝ ↦ Real.smoothTransition (z/d) :=
      Real.smoothTransition.monotone.comp (fun _ _ he ↦ div_le_div_of_nonneg_right he hd.le)
    have smooth : ContDiff ℝ ∞ (fun z : ℝ ↦ Real.smoothTransition (z/d)) := by fun_prop
    have he := ((hasDerivAt_id z).add ((smooth.differentiable (by decide) z).hasDerivAt)).div_const 2
    rw [show deriv f z = _ from he.deriv]
    linarith [ht.deriv_nonneg (x := z)]
  have surj : Surjective f := by
    intro y
    have lo : f (2*y-1) ≤ y := by dsimp [f]; linarith [Real.smoothTransition.le_one ((2*y-1)/d)]
    have hi : y ≤ f (2*y) := by dsimp [f]; linarith [Real.smoothTransition.nonneg (2*y/d)]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show 2*y-1 ≤ 2*y by linarith)
      hf.continuous.continuousOn (show y ∈ Icc (f (2*y-1)) (f (2*y)) from ⟨lo,hi⟩)
    exact ⟨x,hx⟩
  have upper (z : ℝ) (hz : d ≤ z) : f z = 1/2 + z/2 := by
    dsimp only [f]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hd).2 hz)]
    ring
  obtain ⟨I,hI⟩ := exists_height_isotopy_endpoint f hf pos surj (by simp [f]) (by rw [upper 1 hd']; norm_num)
  exact ⟨I,f,hI,strictMono_of_deriv_pos pos,surj,by simp [f],upper⟩

private def reflectHeight (p : Space) : Space := (p.1,p.2.1,1-p.2.2)

private theorem reflectHeight_involutive : Involutive reflectHeight := by
  rintro ⟨x,y,z⟩
  simp [reflectHeight]

private def reflectIsotopy (I : AmbientIsotopy) : AmbientIsotopy := by
  have sm : ContDiff ℝ ∞ reflectHeight := by unfold reflectHeight; fun_prop
  have slab' : MapsTo reflectHeight slab slab := fun p hp ↦
    ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  refine {
    forward := fun q ↦ reflectHeight (I.forward (q.1,reflectHeight q.2))
    backward := fun q ↦ reflectHeight (I.backward (q.1,reflectHeight q.2))
    smooth := sm.comp (I.smooth.comp (contDiff_fst.prodMk (sm.comp contDiff_snd)))
    smooth_inv := sm.comp (I.smooth_inv.comp (contDiff_fst.prodMk (sm.comp contDiff_snd)))
    maps_slab := fun t ht ↦ slab'.comp ((I.maps_slab t ht).comp slab')
    inv_maps_slab := fun t ht ↦ slab'.comp ((I.inv_maps_slab t ht).comp slab')
    left_inv := fun t ht p hp ↦ ?_
    right_inv := fun t ht p hp ↦ ?_
    start := fun p hp ↦ ?_
    fixed := fun t ht p hp ↦ ?_ }
  · rw [reflectHeight_involutive, I.left_inv t ht _ (slab' hp), reflectHeight_involutive]
  · rw [reflectHeight_involutive, I.right_inv t ht _ (slab' hp), reflectHeight_involutive]
  · rw [I.start _ (slab' hp), reflectHeight_involutive]
  · have hs : (reflectHeight p).2.2 = 0 ∨ (reflectHeight p).2.2 = 1 := by
      obtain h|h := hp <;> simp [reflectHeight,h]
    rw [I.fixed t ht _ hs, reflectHeight_involutive]

/-- Stretch the top collar while retaining the exact lower-half compression below it. -/
theorem exists_top_collar_stretch {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ (I : AmbientIsotopy) (f : ℝ → ℝ), (∀ p : Space, I.endpoint p = (p.1,p.2.1,f p.2.2)) ∧
      StrictMono f ∧ Surjective f ∧ f 1 = 1 ∧ ∀ z, z ≤ 1-d → f z = z/2 := by
  obtain ⟨I,f,hI,mono,surj,h₀,upper⟩ := exists_bottom_collar_stretch hd hd'
  refine ⟨reflectIsotopy I, fun z ↦ 1-f (1-z), fun p ↦ ?_, fun x y h ↦ ?_, fun z ↦ ?_, ?_, fun z hz ↦ ?_⟩
  · change reflectHeight (I.endpoint (reflectHeight p)) = _
    rw [hI]
    rfl
  · exact sub_lt_sub_left (mono (sub_lt_sub_left h 1)) 1
  · obtain ⟨x,hx⟩ := surj (1-z)
    exact ⟨1-x,by simp [hx]⟩
  · simp [h₀]
  · change 1 - f (1-z) = z/2
    rw [upper (1-z) (by linarith)]
    ring

end Turaev94.RibbonGraphs
