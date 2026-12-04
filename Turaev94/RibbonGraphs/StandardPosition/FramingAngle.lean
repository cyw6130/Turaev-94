/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CurlProfile
public import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Smooth framing angles and concentration of periodic winding

A nonvanishing smooth pair of frame coefficients on a parameter interval has
a smooth real argument. For a periodic pair the increment of this lift is
one fixed integral multiple of a full turn, independently of the cut.

The lifted phase of the actual framing and a prescribed transition through
the same number of turns differ by a periodic real angle. Its entire linear
homotopy is therefore periodic, including at intermediate times.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Filter Function Complex
open scoped ContDiff Topology

private theorem smooth_log_lift {U : Set ℝ} (op : IsOpen U) (cv : Convex ℝ U) (ne : U.Nonempty)
    {f : ℝ → ℂ} (sm : ContDiffOn ℝ ∞ f U) (nz : ∀ x ∈ U, f x ≠ 0) :
    ∃ l : ℝ → ℂ, ContDiffOn ℝ ∞ l U ∧ ∀ x ∈ U, Complex.exp (l x) = f x := by
  let := cv.contractibleSpace ne
  obtain ⟨l,cl,eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := U)
    (show SimplyConnectedSpace U from inferInstance) op sm.continuousOn (fun ⟨x,hx,he⟩ ↦ nz x hx he)
  refine ⟨l,fun t ht ↦ ?_,fun t ht ↦ eq ht⟩
  have near := op.mem_nhds ht
  have out : ∀ᶠ z in 𝓝 t, l z = l t + Complex.log (f z / f t) := by
    have cont : ContinuousAt (fun z ↦ (l z-l t).im) t :=
      Complex.continuous_im.continuousAt.comp ((cl.continuousAt near).sub continuousAt_const)
    have h : (l t-l t).im ∈ Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
    filter_upwards [near,cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds h)] with z hz hz'
    rw [← show Complex.exp (l z) = f z from eq hz,← show Complex.exp (l t) = f t from eq ht,
      ← Complex.exp_sub,Complex.log_exp hz'.1 hz'.2.le,add_sub_cancel]
  have e : f t / f t ∈ Complex.slitPlane := by rw [div_self (nz t ht)]; exact Complex.one_mem_slitPlane
  have log := (Complex.contDiffAt_log (n := (⊤ : ℕ∞)) e).restrict_scalars ℝ
  have lifted : ContDiffAt ℝ ∞ (fun z ↦ l t + Complex.log (f z / f t)) t :=
    contDiffAt_const.add (log.comp (g := Complex.log) (f := fun z ↦ f z / f t) t ((sm.contDiffAt near).div_const (f t)))
  exact (lifted.congr_of_eventuallyEq out).contDiffWithinAt

private theorem unit_phase (l : ℂ) : (‖Complex.exp l‖ : ℂ) * Complex.exp (l.im*Complex.I) = Complex.exp l := by
  rw [Complex.norm_exp,Complex.ofReal_exp,← Complex.exp_add,Complex.re_add_im]

/-- A smooth argument on any convex open interval where the frame is nonzero. -/
theorem exists_smooth_frame_angle {U : Set ℝ} (op : IsOpen U) (cv : Convex ℝ U) (ne : U.Nonempty)
    {f : ℝ → ℂ} (sm : ContDiffOn ℝ ∞ f U) (nz : ∀ x ∈ U, f x ≠ 0) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ U ∧
      ∀ t ∈ U, (‖f t‖ : ℂ) * Complex.exp (θ t*Complex.I) = f t := by
  obtain ⟨l,sl,exp⟩ := smooth_log_lift op cv ne sm nz
  exact ⟨fun t ↦ (l t).im,Complex.imCLM.contDiff.comp_contDiffOn sl,fun t ht ↦ exp t ht ▸ unit_phase (l t)⟩

/-- The argument of a periodic frame has a single integer increment on the
entire real line, so subtracting its linear winding yields a periodic angle. -/
theorem exists_periodic_frame_angle {f : ℝ → ℂ} (sm : ContDiff ℝ ∞ f)
    (nz : ∀ t, f t ≠ 0) (per : Periodic f 1) :
    ∃ (k : ℤ) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ ∧
      (∀ t, (‖f t‖ : ℂ) * Complex.exp (θ t*Complex.I) = f t) ∧
      ∀ t, θ (t+1) = θ t + (k : ℝ)*(2*Real.pi) := by
  obtain ⟨l,sl,exp⟩ := smooth_log_lift isOpen_univ convex_univ univ_nonempty sm.contDiffOn (fun t _ ↦ nz t)
  have log := contDiffOn_univ.mp sl
  let Δ (t : ℝ) := l (t+1) - l t
  have reg : ContDiff ℝ ∞ Δ := (log.comp (contDiff_id.add contDiff_const)).sub log
  have one (t) : Complex.exp (Δ t) = 1 := by
    dsimp only [Δ]
    rw [Complex.exp_sub,exp _ trivial,per,exp _ trivial,div_self (nz t)]
  have const (t : ℝ) : Δ t = Δ 0 := by
    apply is_const_of_deriv_eq_zero (reg.differentiable (by decide)) _ t 0
    intro x
    have d := ((reg.differentiable (by decide) x).hasDerivAt.cexp).deriv
    rw [show (fun u ↦ Complex.exp (Δ u)) = fun _ ↦ 1 from funext one,deriv_const,one,one_mul] at d
    exact d.symm
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp (one 0)
  refine ⟨k,fun t ↦ (l t).im,Complex.imCLM.contDiff.comp log,fun t ↦ exp t trivial ▸ unit_phase (l t),fun t ↦ ?_⟩
  have h := congrArg Complex.im ((const t).trans hk)
  simp only [Δ,Complex.sub_im] at h
  simp at h
  linarith

end Turaev94.RibbonGraphs.StandardPosition

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Filter Function
open scoped ContDiff Topology

private theorem periodic_extension {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (seam : (fun t ↦ f (t+1)) =ᶠ[𝓝 0] f) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ Periodic α 1 ∧ EqOn α f (Icc 0 1) := by
  let wrap := toIcoMod (show (0 : ℝ) < 1 from zero_lt_one) 0
  let α := f ∘ wrap
  have per : Periodic α 1 := fun t ↦ congrArg f (toIcoMod_add_right zero_lt_one 0 t)
  have same (t : ℝ) (ht : t ∈ Ico 0 1) : α t = f t := congrArg f ((toIcoMod_eq_self _).mpr (by simpa using ht))
  have atZero : α =ᶠ[𝓝 0] f := by
    filter_upwards [seam,Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with t agree ht
    by_cases h : 0 ≤ t
    · exact same t ⟨h,ht.2⟩
    · have h' : t+1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩
      exact (per t).symm.trans ((same _ h').trans agree)
  have core (t : ℝ) (ht : t ∈ Ico 0 1) : ContDiffAt ℝ ∞ α t := by
    rcases ht.1.eq_or_lt with he|hp
    · subst t
      exact sm.contDiffAt.congr_of_eventuallyEq atZero
    · exact sm.contDiffAt.congr_of_eventuallyEq (mem_of_superset (Ioo_mem_nhds hp ht.2)
        fun z hz ↦ same z ⟨hz.1.le,hz.2⟩)
  refine ⟨α,contDiff_iff_contDiffAt.mpr (fun t ↦ ?_),per,fun t ht ↦ ?_⟩
  · let n := toIcoDiv (show (0 : ℝ) < 1 from zero_lt_one) 0 t
    have h := core (wrap t) (toIcoMod_mem_Ico' zero_lt_one t)
    have cs : ContDiffAt ℝ ∞ α (t - n • (1 : ℝ)) := h
    exact (cs.comp t (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (per.sub_zsmul_eq n (x := u)).symm)
  · rcases ht.2.lt_or_eq with h|rfl
    · exact same t ⟨ht.1,h⟩
    · have z := seam.self_of_nhds
      simpa using (per 0).trans (atZero.self_of_nhds.trans z.symm)

/-- The annular frame can be rotated by a periodic real-valued angle so that
its entire winding follows any smooth prescribed transition which is zero
and one near the two ends of the fundamental interval. -/
theorem exists_annular_winding_rotation {f : ℝ → ℂ} (sm : ContDiff ℝ ∞ f)
    (nz : ∀ t, f t ≠ 0) (per : Periodic f 1) :
    ∃ k : ℤ, ∀ {v : ℝ → ℝ}, ContDiff ℝ ∞ v → (v =ᶠ[𝓝 0] fun _ ↦ 0) →
      (v =ᶠ[𝓝 1] fun _ ↦ 1) → ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ Periodic α 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      f t * Complex.exp (α t*Complex.I) =
        (‖f t‖ : ℂ) * Complex.exp (((k : ℝ)*(2*Real.pi)*v t : ℝ)*Complex.I) := by
  obtain ⟨k,θ,cs,phase,shift⟩ := exists_periodic_frame_angle sm nz per
  refine ⟨k,?_⟩
  intro v sv lo hi
  let δ := (k : ℝ)*(2*Real.pi)
  let g t := δ*v t - θ t
  have sg : ContDiff ℝ ∞ g := (contDiff_const.mul sv).sub cs
  have atHi : Tendsto (fun t : ℝ ↦ t+1) (𝓝 0) (𝓝 1) := by
    simpa using ((continuous_id.add continuous_const).continuousAt (x := (0 : ℝ)) (f := fun t : ℝ ↦ t+1)).tendsto
  obtain ⟨α,sa,pa,agree⟩ := periodic_extension sg (by
    filter_upwards [lo,atHi.eventually hi] with t bot top
    dsimp only [g]
    rw [top,bot,shift,mul_one,mul_zero]
    dsimp only [δ]
    ring)
  refine ⟨α,sa,pa,fun t ht ↦ ?_⟩
  conv_lhs => rw [← phase t]
  rw [agree ht,mul_assoc,← Complex.exp_add]
  apply congrArg (fun z ↦ (‖f t‖ : ℂ) * Complex.exp z)
  dsimp [g,δ]
  push_cast
  ring

end Turaev94.RibbonGraphs.StandardPosition
