/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
public import Turaev94.RibbonGraphs.CategoryLaws.NormalFactor
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp

/-!
# Positive normal derivative of an isotopy fixing the boundary

In the inward coordinate at the bottom plane, the smooth forward height
is the input height times a smooth factor. The inverse identity on the
slab forces this factor to be strictly positive along the boundary.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set Filter
open scoped ContDiff Topology

/-- The time parameter and horizontal coordinates are grouped separately from the height. -/
noncomputable def planeMotion (I : AmbientIsotopy) (p : Space × ℝ) : Space :=
  I.forward (Real.smoothTransition p.1.1,p.1.2.1,p.1.2.2,p.2)

theorem smooth_planeMotion (I : AmbientIsotopy) : ContDiff ℝ ∞ I.planeMotion := by
  unfold planeMotion
  apply I.smooth.comp
  fun_prop

theorem planeMotion_zero (I : AmbientIsotopy) (x : Space) : I.planeMotion (x,0) = (x.2.1,x.2.2,0) :=
  I.fixed _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩ _ (.inl rfl)

/-- The normal component factors smoothly, with a positive factor on the boundary plane. -/
theorem exists_positive_normal_factor (I : AmbientIsotopy) :
    ∃ a : Space × ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ p, (I.planeMotion p).2.2 = p.2*a p) ∧
      ∀ x, 0 < a (x,0) := by
  have factors (J : AmbientIsotopy) := exists_smooth_normal_factor
    (fun p ↦ (J.planeMotion p).2.2) J.smooth_planeMotion.snd.snd (fun x ↦ congrArg (fun v : Space ↦ v.2.2) (J.planeMotion_zero x))
  obtain ⟨a,sa,fac,_⟩ := factors I
  obtain ⟨b,sb,back,_⟩ := factors I.symm
  refine ⟨a,sa,fac,fun x ↦ ?_⟩
  let P (z : ℝ) := I.planeMotion (x,z)
  let Q (z : ℝ) : Space × ℝ := ((x.1,(P z).1,(P z).2.1),(P z).2.2)
  have cp : Continuous P := I.smooth_planeMotion.continuous.comp (continuous_const.prodMk continuous_id)
  have cq : Continuous Q := (continuous_const.prodMk (cp.fst.prodMk cp.snd.fst)).prodMk cp.snd.snd
  let S := {z : ℝ | 0 ≤ a (x,z) ∧ a (x,z)*b (Q z) = 1}
  have closed : IsClosed S := (isClosed_le continuous_const (sa.continuous.comp (continuous_const.prodMk continuous_id))).inter
    (isClosed_eq ((sa.continuous.comp (continuous_const.prodMk continuous_id)).mul (sb.continuous.comp cq)) continuous_const)
  have inc : Ioc (0:ℝ) 1 ⊆ S := by
    intro z hz
    have tz : (Real.smoothTransition x.1 : ℝ) ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    have lower := I.maps_slab _ tz (x := (x.2.1,x.2.2,z)) (show z ∈ Icc 0 1 from ⟨hz.1.le,hz.2⟩)
    have inv := I.left_inv _ tz (x.2.1,x.2.2,z) ⟨hz.1.le,hz.2⟩
    have eq : (I.symm.planeMotion (Q z)).2.2 = z := congrArg (fun v : Space ↦ v.2.2) inv
    have h := fac (x,z)
    change (P z).2.2 = z*a (x,z) at h
    rw [back] at eq
    change (P z).2.2*b (Q z) = z at eq
    rw [h,mul_assoc] at eq
    have hn : 0 ≤ (P z).2.2 := lower.1
    rw [h] at hn
    exact ⟨nonneg_of_mul_nonneg_right hn hz.1,
      (mul_left_cancel₀ hz.1.ne' (eq.trans (mul_one z).symm))⟩
  have both := closure_minimal inc closed
  rw [closure_Ioc zero_ne_one] at both
  obtain ⟨nonneg,eq⟩ := both (show 0 ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  exact lt_of_le_of_ne nonneg (fun h ↦ by rw [← h,zero_mul] at eq; exact zero_ne_one eq)

end Turaev94.RibbonGraphs.AmbientIsotopy

