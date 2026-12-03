/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.EventHeightProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compressing a height interval inside an open neighborhood

A small smooth displacement toward an interior point has positive derivative
on the entire real line. Repeating the same increasing map contracts the
original interval into a prescribed neighborhood. All iterates agree with the
identity off the original compact support.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Filter Set Function
open scoped Topology ContDiff

theorem exists_increasing_height_compression {a b c : ℝ} {Y V : Set ℝ}
    (center : c ∈ Icc a b) (op : IsOpen Y) (inside : Icc a b ⊆ Y) (target : V ∈ 𝓝 c) :
    ∃ (g : ℝ → ℝ) (K : Set ℝ), ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧
      IsCompact K ∧ K ⊆ Y ∧ EqOn g id Kᶜ ∧ MapsTo g (Icc a b) V := by
  obtain ⟨β,sm,compact,sub,one⟩ := exists_smooth_plateau isCompact_Icc op inside
  let K := tsupport β
  let d (z : ℝ) := β z * (c-z)
  have ds : ContDiff ℝ ∞ d := sm.mul (contDiff_const.sub contDiff_id)
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, 0 < 1 + t * deriv d z := by
    apply compact.eventually_forall_of_forall_eventually
    intro z _
    have ct : Continuous (fun v : ℝ × ℝ ↦ 1 + v.1 * deriv d v.2) :=
      continuous_const.add (continuous_fst.mul ((ds.continuous_deriv (by simp)).comp continuous_snd))
    exact continuousAt_const.eventually_lt ct.continuousAt (show (0 : ℝ) < 1 + 0 * deriv d z by norm_num)
  obtain ⟨t,hpos,ht⟩ := ((small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  let step (z : ℝ) := z + t * d z
  have stepSm : ContDiff ℝ ∞ step := contDiff_id.add (contDiff_const.mul ds)
  have fixed (z : ℝ) (hz : z ∉ K) : step z = z := by simp [step,d,image_eq_zero_of_notMem_tsupport hz]
  have slope (z : ℝ) : 0 < deriv step z := by
    by_cases hz : z ∈ K
    · have der := (hasDerivAt_id z).add (((ds.differentiable (by decide) z).hasDerivAt).const_mul t)
      exact der.deriv ▸ hpos z hz
    · have nb : ∀ᶠ u in 𝓝 z, u ∉ K := (isClosed_tsupport β).isOpen_compl.mem_nhds hz
      have eq : step =ᶠ[𝓝 z] id := nb.mono fixed
      simp [eq.deriv_eq]
  let r := 1-t
  have hr : 0 < r := sub_pos.mpr ht.2
  have hr' : r < 1 := sub_lt_self _ ht.1
  let φ (v z : ℝ) := c + v * (z-c)
  have mem {v z : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc a b) : φ v z ∈ Icc a b := by
    have eq : φ v z = (1-v) • c + v • z := by simp only [φ,smul_eq_mul]; ring
    rw [eq]
    exact convex_Icc a b center hz (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel ..)
  have model (z : ℝ) (hz : z ∈ Icc a b) : step z = φ r z := by
    dsimp only [step,d,φ,r]
    rw [(one z hz).self_of_nhds]; ring
  have shrink : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ z ∈ Icc a b, φ v z ∈ V := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z _
    have ct : Continuous (uncurry φ) := continuous_const.add
      (continuous_fst.mul (continuous_snd.sub continuous_const))
    exact ct.continuousAt.preimage_mem_nhds (by simpa [uncurry,φ] using target)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').eventually shrink).exists
  have iter (n : ℕ) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧
      EqOn g id Kᶜ ∧ ∀ z ∈ Icc a b, g z = φ (r^n) z := by
    induction n with
    | zero => exact ⟨id,contDiff_id,fun _ ↦ by simp,fun _ _ ↦ rfl,fun z _ ↦ by simp [φ]⟩
    | succ n ih =>
      obtain ⟨g,gs,gp,gfix,eq⟩ := ih
      refine ⟨step ∘ g,stepSm.comp gs,fun z ↦ ?_,fun z hz ↦ ?_,fun z hz ↦ ?_⟩
      · rw [deriv_comp _ (stepSm.differentiable (by decide) _) (gs.differentiable (by decide) _)]
        exact mul_pos (slope _) (gp _)
      · exact (congrArg step (gfix hz)).trans (fixed z hz)
      · rw [comp_apply,eq z hz,model _ (mem ⟨pow_nonneg hr.le _,pow_le_one₀ hr.le hr'.le⟩ hz)]
        simp only [φ,pow_succ]; ring
  obtain ⟨g,gs,gp,gfix,eq⟩ := iter n
  exact ⟨g,K,gs,gp,compact,sub,gfix,fun z hz ↦ eq z hz ▸ hn z hz⟩

/-- A smooth cutoff bounded between zero and one, including on its transition region. -/
theorem exists_unit_plateau {a b : ℝ} {U : Set ℝ} (op : IsOpen U) (sub : Icc a b ⊆ U) :
    ∃ (β : ℝ → ℝ) (K : Set ℝ), ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Icc 0 1) ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ x ∉ K, β x = 0) ∧ ∀ x ∈ Icc a b, β =ᶠ[𝓝 x] fun _ ↦ 1 := by
  obtain ⟨f,sm,compact,hK,one⟩ := exists_smooth_plateau isCompact_Icc op sub
  refine ⟨Real.smoothTransition ∘ f,tsupport f,Real.smoothTransition.contDiff.comp sm,
    fun _ ↦ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,compact,hK,
    fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · simp [image_eq_zero_of_notMem_tsupport hx]
  · filter_upwards [one x hx] with y hy
    simp [hy]

end Turaev94.RibbonGraphs
