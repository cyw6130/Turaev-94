/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.FramingAngle
public import Turaev94.RibbonGraphs.ProjectionProofs.EventHeightProfile
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concentration of band winding relative to its two bases

Choose the two integral lifts about which the endpoint directions lie in the
positive half-plane. The intervening turns can be placed in any prescribed
compact interior window. The real rotation vanishes near each endpoint and
keeps the direction positive wherever the window profile is at either end.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Filter Function
open scoped Topology ContDiff

private theorem exists_band_phase {f : ℝ → ℂ} (sm : ContDiff ℝ ∞ f)
    (nz : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (‖f t‖ : ℂ) * Complex.exp (θ t*Complex.I) = f t := by
  let K := Icc (0 : ℝ) 1
  obtain ⟨d,hd,hU⟩ := isCompact_Icc.exists_thickening_subset_open (isOpen_ne_fun sm.continuous continuous_const)
    (show K ⊆ {t | f t ≠ 0} from nz)
  let U := Metric.thickening d K
  have op : IsOpen U := Metric.isOpen_thickening
  have sub : K ⊆ U := Metric.self_subset_thickening hd _
  obtain ⟨θ,cs,phase⟩ := exists_smooth_frame_angle op ((convex_Icc _ _).thickening d)
    ⟨0,sub ⟨le_rfl,zero_le_one⟩⟩ sm.contDiffOn hU
  obtain ⟨b,sb,_,supp,one⟩ := exists_smooth_plateau isCompact_Icc op sub
  refine ⟨fun t ↦ b t*θ t,contDiff_iff_contDiffAt.mpr fun t ↦ ?_,fun t ht ↦ ?_⟩
  · by_cases h : t ∈ tsupport b
    · exact sb.contDiffAt.mul (cs.contDiffAt (op.mem_nhds (supp h)))
    · apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with u hu
      rw [image_eq_zero_of_notMem_tsupport hu,zero_mul]
  · simpa only [(one t ht).self_of_nhds,one_mul] using phase t (sub ht)

private theorem exists_near_turn {θ : ℝ} {w : ℂ} (positive : 0 < w.re)
    (phase : (‖w‖ : ℂ) * Complex.exp (θ*Complex.I) = w) :
    ∃ n : ℤ, |θ - (n : ℝ)*(2*Real.pi)| < Real.pi/2 := by
  have nz : w ≠ 0 := fun e ↦ by simp [e] at positive
  have eq := mul_left_cancel₀ (show (‖w‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr nz)
    (phase.trans (Complex.norm_mul_exp_arg_mul_I w).symm)
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
  have h := congrArg Complex.im hn
  simp at h
  refine ⟨n,?_⟩
  rw [show θ - (n : ℝ)*(2*Real.pi) = w.arg by linarith]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl positive)

/-- Rotate the framing by a compactly supported real angle relative to both
band ends. On the specified interior window the angle is the exact integral
curl profile. Outside, either plateau of the profile gives positive framing. -/
theorem exists_band_winding_rotation {f : ℝ → ℂ} (sm : ContDiff ℝ ∞ f)
    (nz : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) (lo : 0 < (f 0).re) (hi : 0 < (f 1).re)
    : ∃ k : ℤ, ∀ {v : ℝ → ℝ}, ContDiff ℝ ∞ v → v 0 = 0 → v 1 = 1 →
      ∀ {S : Set ℝ}, IsCompact S → S ⊆ Ioo 0 1 → ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ tsupport α ⊆ Ioo 0 1 ∧
      (∀ t ∈ S, f t * Complex.exp (α t*Complex.I) =
        (‖f t‖ : ℂ) * Complex.exp (((k : ℝ)*(2*Real.pi)*v t : ℝ)*Complex.I)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, v t = 0 ∨ v t = 1 → 0 < (f t * Complex.exp (α t*Complex.I)).re := by
  obtain ⟨θ,cs,phase⟩ := exists_band_phase sm nz
  obtain ⟨m,hm⟩ := exists_near_turn lo (phase _ ⟨le_rfl,zero_le_one⟩)
  obtain ⟨n,hn⟩ := exists_near_turn hi (phase _ ⟨zero_le_one,le_rfl⟩)
  refine ⟨n-m,?_⟩
  intro v sv v₀ v₁ S cp ins
  let d (j : ℤ) := (j : ℝ)*(2*Real.pi)
  let v' t := d m + d (n-m)*v t
  have sv' : ContDiff ℝ ∞ v' := contDiff_const.add (contDiff_const.mul sv)
  have bot : v' 0 = d m := by simp [v',v₀]
  have top : v' 1 = d n := by simp [v',v₁,d]; ring
  let bad := Icc (0 : ℝ) 1 ∩ {t | Real.pi/2 ≤ |θ t-v' t|}
  have compact : IsCompact bad := isCompact_Icc.inter_right (isClosed_le continuous_const (cs.continuous.sub sv'.continuous).abs)
  obtain ⟨b,sb,_,supp,one⟩ := exists_smooth_plateau (compact.union cp) isOpen_Ioo (union_subset (by
    intro t ht
    exact ⟨ht.1.1.lt_of_ne (fun eq ↦ by subst t; exact (not_le_of_gt (show |θ 0 - v' 0| < Real.pi/2 by rw [bot]; exact hm)) ht.2),
      ht.1.2.lt_of_ne (fun eq ↦ by subst t; exact (not_le_of_gt (show |θ 1 - v' 1| < Real.pi/2 by rw [top]; exact hn)) ht.2)⟩) ins)
  let β t := Real.smoothTransition (b t)
  let α t := β t * (v' t-θ t)
  have sβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp sb
  have eqB {t} (ht : t ∈ bad ∪ S) : β t = 1 := by simp [β,(one t ht).self_of_nhds]
  have rot (t) (ht : t ∈ Icc (0 : ℝ) 1) : f t * Complex.exp (α t*Complex.I) =
      (‖f t‖ : ℂ) * Complex.exp (((θ t + α t : ℝ) : ℂ)*Complex.I) := by
    conv_lhs => rw [← phase t ht,mul_assoc,← Complex.exp_add]
    simp [add_mul]
  have turn (j : ℤ) : Complex.exp ((d j : ℝ)*Complex.I) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    exact ⟨j,by simp [d]; ring⟩
  refine ⟨α,sβ.mul (sv'.sub cs),?_,?_,?_⟩
  · apply Subset.trans _ supp
    apply closure_mono
    intro t ht
    by_contra out
    exact ht (by simp [α,β,show b t = 0 from notMem_support.mp out])
  · intro t ht
    rw [rot t ⟨(ins ht).1.le,(ins ht).2.le⟩]
    have e : θ t + α t = v' t := by simp [α,eqB (.inr ht)]
    rw [e]
    have h : ((v' t : ℝ) : ℂ)*Complex.I = (d m : ℝ)*Complex.I +
        ((d (n-m)*v t : ℝ) : ℂ)*Complex.I := by push_cast [v']; ring
    rw [h,Complex.exp_add,turn,one_mul]
  · intro t ht h
    obtain ⟨j,hj⟩ : ∃ j : ℤ, v' t = d j := by
      rcases h with h|h
      · exact ⟨m,by simp [v',h]⟩
      · exact ⟨n,by simp [v',d,h]; ring⟩
    have small : |θ t+α t-v' t| < Real.pi/2 := by
      by_cases big : Real.pi/2 ≤ |θ t-v' t|
      · simp [α,eqB (.inl ⟨ht,big⟩),Real.pi_pos]
      · rw [show θ t+α t-v' t = (1-β t)*(θ t-v' t) by dsimp [α]; ring,abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
        exact ((mul_le_mul_of_nonneg_right (show 1-β t ≤ 1 from sub_le_self _ (Real.smoothTransition.nonneg _))
          (abs_nonneg _)).trans (one_mul _).le).trans_lt (lt_of_not_ge big)
    have pos := Real.cos_pos_of_mem_Ioo (abs_lt.mp small)
    have co : Real.cos (θ t+α t-v' t) = Real.cos (θ t+α t) := hj ▸ Real.cos_sub_int_mul_two_pi _ j
    rw [rot t ht,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
    exact mul_pos (norm_pos_iff.mpr (nz t ht)) (co ▸ pos)

end Turaev94.RibbonGraphs.StandardPosition
