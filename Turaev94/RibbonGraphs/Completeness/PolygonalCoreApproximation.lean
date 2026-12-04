/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.RoundedMesh
public import Turaev94.RibbonGraphs.Completeness.HeightContinuation

/-!
# Uniform approximation of material core arcs

Sample the material curve on a uniform spatial mesh and round the internal vertices.
Uniform continuity of the material velocity on the time-parameter rectangle gives one
mesh for every time and every core. The estimates are in the original curve parameter.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RoundedMesh

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform mesh of the unit interval with `n+1` chords. The rounding window at each
internal vertex occupies one quarter of a chord on each side. -/
def unitMesh (n : ℕ) : RoundedMesh where
  step := 1 / ((n:ℝ)+1)
  radius := 1 / ((n:ℝ)+1) / 4
  radius_pos := by positivity
  separated := by
    have h : 0 < 1 / ((n:ℝ)+1) := by positivity
    linarith only [h]

theorem unitMesh_last (n : ℕ) : (unitMesh n).knot (n+1) = 1 := by
  simp only [knot, unitMesh, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Rounded arc through the inscribed chord lines of a parametrized curve. -/
def inscribed (M : RoundedMesh) (f : ℝ → V) (n : ℕ) : ℝ → V :=
  M.arc (f ∘ M.knot) n

theorem inscribed_endpoints (f : ℝ → V) (n : ℕ) :
    (unitMesh n).inscribed f n 0 = f 0 ∧ (unitMesh n).inscribed f n 1 = f 1 := by
  let M := unitMesh n
  have last : M.knot (n+1) = 1 := unitMesh_last n
  change M.arc _ n 0 = _ ∧ M.arc _ n 1 = _
  rw [M.arc_zero, ← last, M.arc_last]
  exact ⟨congrArg f M.knot_zero,rfl⟩

private theorem chord_bound (M : RoundedMesh) (f : ℝ → V) (hf : Differentiable ℝ f)
    (i : ℕ) {v : V} {c : ℝ}
    (bound : ∀ y ∈ Icc (M.knot i) (M.knot (i+1)), ‖deriv f y-v‖ ≤ c) :
    ‖M.velocity (f ∘ M.knot) i - v‖ ≤ c := by
  let a := M.knot i
  let b := M.knot (i+1)
  have step : b-a = M.step := by dsimp only [a,b]; rw [M.knot_succ,add_sub_cancel_left]
  have hab : a ≤ b := by linarith only [step,M.step_pos]
  have diff (y : ℝ) : HasDerivAt (fun z ↦ f z-z • v) (deriv f y-v) y := by
    simpa only [one_smul, Pi.sub_def, id_eq] using (hf y).hasDerivAt.sub ((hasDerivAt_id y).smul_const v)
  have est := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := a) (b := b) (fun y _ ↦ (diff y).hasDerivWithinAt)
    (fun y hy ↦ bound y (Ico_subset_Icc_self hy)) b (right_mem_Icc.mpr hab)
  have eq : f b - b • v - (f a - a • v) = (f b-f a) - M.step • v := by
    rw [← step, sub_smul]
    abel
  rw [eq,step] at est
  have scale : M.velocity (f ∘ M.knot) i - v = M.step⁻¹ • ((f b-f a) - M.step • v) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ M.step_pos.ne',one_smul]
    rfl
  rw [scale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr M.step_pos.le)]
  calc
    _ ≤ M.step⁻¹ * (c*M.step) := mul_le_mul_of_nonneg_left est (inv_nonneg.mpr M.step_pos.le)
    _ = c := by field_simp [M.step_pos.ne']

/-- All sufficiently fine meshes approximate the positions and velocities of a jointly
smooth family on the whole time-parameter square. -/
theorem eventually_inscribed_close {F : ℝ × ℝ → V} (hF : ContDiff ℝ ∞ F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ τ ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      let f := fun u ↦ F (τ,u)
      let p := (unitMesh n).inscribed f n
      ‖p x-f x‖ < ε ∧ ‖deriv p x-deriv f x‖ < ε := by
  let U := Icc (0:ℝ) 1
  have comp : IsCompact (U ×ˢ U) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,modulus⟩ := Metric.uniformContinuousOn_iff.mp
    (comp.uniformContinuousOn_of_continuous (AmbientIsotopy.contDiff_strandDeriv hF).continuous.continuousOn)
    (ε/2) (half_pos hε)
  have fine : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < δ/2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hδ)
  filter_upwards [fine] with n small τ hτ
  let M := unitMesh n
  let f (u : ℝ) := F (τ,u)
  have smooth : ContDiff ℝ ∞ f := hF.comp (contDiff_const.prodMk contDiff_id)
  let p := M.inscribed f n
  have last : M.knot (n+1) = 1 := unitMesh_last n
  have small' : M.step < δ/2 := small
  have db (x : ℝ) (hx : x ∈ U) : ‖deriv p x - deriv f x‖ ≤ ε/2 := by
    apply M.norm_deriv_arc_sub_le (f ∘ M.knot) n (last.symm ▸ hx)
    intro i hi lo up
    apply M.chord_bound f (smooth.differentiable (by decide))
    intro y hy
    have start : 0 ≤ M.knot i := mul_nonneg (Nat.cast_nonneg _) M.step_pos.le
    have stop : M.knot (i+1) ≤ 1 := by
      rw [← last]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hi) M.step_pos.le
    have inU : y ∈ U := ⟨start.trans hy.1,hy.2.trans stop⟩
    have near : dist (τ,y) (τ,x) < δ := by
      rw [dist_prod_same_left,Real.dist_eq,abs_lt]
      have succ := M.knot_succ i
      constructor <;> linarith only [hy.1,hy.2,lo,up,succ,M.radius_pos,M.separated,small']
    exact le_of_lt (by simpa only [f, AmbientIsotopy.strandDeriv, dist_eq_norm] using modulus (τ,y) ⟨hτ,inU⟩ (τ,x) ⟨hτ,hx⟩ near)
  intro x hx
  have dp := (M.contDiff_arc (f ∘ M.knot) n).differentiable (by decide)
  have diff (y : ℝ) : HasDerivAt (fun z ↦ p z - f z) (deriv p y-deriv f y) y :=
    (dp y).hasDerivAt.sub ((smooth.differentiable (by decide) y).hasDerivAt)
  have est := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := 1) (fun y _ ↦ (diff y).hasDerivWithinAt)
    (fun y hy ↦ db y (Ico_subset_Icc_self hy)) x hx
  have zero : p 0 = f 0 := (inscribed_endpoints f n).1
  simp only [zero,sub_self,sub_zero] at est
  exact ⟨(est.trans (mul_le_of_le_one_right (half_pos hε).le hx.2)).trans_lt (half_lt_self hε),
    (db x hx).trans_lt (half_lt_self hε)⟩

end RoundedMesh

namespace AmbientIsotopy

/-- The same subdivision approximates all material core arcs of a ribbon isotopy at
every time, including both endpoints of each fundamental parameter interval. -/
theorem eventually_inscribed_cores_close {k l : ℕ} (I : AmbientIsotopy) (G : RibbonSurface k l)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : G.Strand, ∀ τ ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      let f := fun u ↦ I.movingCore G r (τ,u)
      let p := (RoundedMesh.unitMesh n).inscribed f n
      ‖p x-f x‖ < ε ∧ ‖deriv p x-deriv f x‖ < ε :=
  eventually_all.mpr fun r ↦ RoundedMesh.eventually_inscribed_close (I.contDiff_movingCore G r) hε

end AmbientIsotopy

end

end Turaev94.RibbonGraphs
