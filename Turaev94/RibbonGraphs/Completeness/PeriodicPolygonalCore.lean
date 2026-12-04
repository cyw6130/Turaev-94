/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.PolygonalCoreApproximation
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Rounded polygons on periodic core curves

Sample three periods on a single mesh and use the middle period. The full
rounding windows at its endpoints agree after translation. Thus periodizing
the polygon glues its smooth charts, including the chart at the annular seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace RoundedMesh

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rounded chain restricted to the middle copy of a tripled parameter interval. -/
def middlePeriod (n : ℕ) (f : ℝ → V) (x : ℝ) : V :=
  (unitMesh (3*n+2)).inscribed (fun y ↦ f (3*y-1)) (3*n+2) ((x+1)/3)

private theorem seam_middlePeriod (n : ℕ) (f : ℝ → V) (per : Periodic f 1) :
    (fun x ↦ middlePeriod n f (x+1)) =ᶠ[𝓝 0] middlePeriod n f := by
  let M := unitMesh (3*n+2)
  let P (i : ℕ) := f (3*M.knot i-1)
  have shift (i : ℕ) : M.knot (i+(n+1)) = M.knot i + 1/3 := by
    simp only [M,knot,unitMesh,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  have first : M.knot (n+1) = 1/3 := by simpa only [Nat.zero_add,M.knot_zero,zero_add] using shift 0
  have periodic (i : ℕ) : P (i+(n+1)) = P i := by
    dsimp only [P]
    rw [shift,show 3*(M.knot i+1/3)-1 = (3*M.knot i-1)+1 by ring,per]
  have speed (i : ℕ) : M.velocity P (i+(n+1)) = M.velocity P i := by
    simp only [velocity,show i+(n+1)+1 = i+1+(n+1) by omega,periodic]
  let j := n+(n+1)
  have center : j+1 = (n+1)+(n+1) := by dsimp [j]; omega
  have second : M.knot (j+1) = 2/3 := by rw [center,shift,first]; ring
  have pos := M.radius_pos
  filter_upwards [Ioo_mem_nhds (show -(3*M.radius) < 0 by linarith)
    (show 0 < 3*M.radius by linarith)] with x hx
  have ha : (x+1)/3 ∈ Icc (M.knot (n+1)-M.radius) (M.knot (n+1)+M.radius) := by
    rw [first]; constructor <;> linarith only [hx.1,hx.2]
  have hb : (x+1+1)/3 ∈ Icc (M.knot (j+1)-M.radius) (M.knot (j+1)+M.radius) := by
    rw [second]; constructor <;> linarith only [hx.1,hx.2]
  change M.arc P (3*n+2) ((x+1+1)/3) = M.arc P (3*n+2) ((x+1)/3)
  rw [M.arc_on_window P (i := j) (by dsimp [j]; omega) hb,
    M.arc_on_window P (i := n) (by omega) ha,second,first,center,periodic,speed n,speed (n+1)]
  congr 1
  ring

/-- Periodic rounded polygon with `n+1` chords in one fundamental interval. -/
def periodicInscribed (n : ℕ) (f : ℝ → V) (x : ℝ) : V :=
  middlePeriod n f (toIcoMod (zero_lt_one : (0:ℝ) < 1) 0 x)

theorem periodic_periodicInscribed (n : ℕ) (f : ℝ → V) : Periodic (periodicInscribed n f) 1 :=
  fun t ↦ congrArg (middlePeriod n f) (toIcoMod_add_right zero_lt_one 0 t)

private theorem germ_periodicInscribed (n : ℕ) (f : ℝ → V) (per : Periodic f 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    periodicInscribed n f =ᶠ[𝓝 x] middlePeriod n f := by
  let F := periodicInscribed n f
  let G := middlePeriod n f
  have period := periodic_periodicInscribed n f
  have agree (y : ℝ) (hy : y ∈ Ico (0:ℝ) 1) : F y = G y :=
    congrArg G ((toIcoMod_eq_self _).mpr (by simpa using hy))
  have seam := seam_middlePeriod n f per
  have atZero : F =ᶠ[𝓝 0] G := by
    filter_upwards [seam,Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with y he hy
    by_cases h : 0 ≤ y
    · exact agree y ⟨h,hy.2⟩
    · exact (period y).symm.trans ((agree (y+1) ⟨by linarith only [hy.1],by linarith⟩).trans he)
  rcases hx.1.eq_or_lt with eq | pos
  · simpa only [← eq] using atZero
  rcases hx.2.lt_or_eq with small | rfl
  · exact Filter.mem_of_superset (Ioo_mem_nhds pos small) fun y hy ↦ agree y ⟨hy.1.le,hy.2⟩
  · have shift : Tendsto (fun y : ℝ ↦ y-1) (𝓝 1) (𝓝 0) := by
      have h : Continuous (fun y : ℝ ↦ y-1) := continuous_id.sub continuous_const
      simpa only [sub_self] using h.tendsto 1
    filter_upwards [shift.eventually (atZero.and seam)] with y hy
    have h₁ := period (y-1)
    have h₂ := hy.2
    simp only [sub_add_cancel] at h₁ h₂
    exact h₁.trans (hy.1.trans h₂.symm)

theorem contDiff_periodicInscribed (n : ℕ) (f : ℝ → V) (per : Periodic f 1) :
    ContDiff ℝ ∞ (periodicInscribed n f) := by
  let M := unitMesh (3*n+2)
  have outer : ContDiff ℝ ∞ (middlePeriod n f) :=
    (M.contDiff_arc _ _).comp ((contDiff_id.add contDiff_const).div_const 3)
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  let m := toIcoDiv (zero_lt_one : (0:ℝ) < 1) 0 t
  have inU := toIcoMod_mem_Ico' (zero_lt_one : (0:ℝ) < 1) t
  have sm : ContDiffAt ℝ ∞ (periodicInscribed n f) (t - m • (1:ℝ)) :=
    outer.contDiffAt.congr_of_eventuallyEq (germ_periodicInscribed n f per (Ico_subset_Icc_self inU))
  have shift : ContDiffAt ℝ ∞ (fun u : ℝ ↦ u-m • (1:ℝ)) t := contDiffAt_id.sub contDiffAt_const
  have localSmooth : ContDiffAt ℝ ∞ (periodicInscribed n f ∘ (fun y : ℝ ↦ y-m • (1:ℝ))) t :=
    sm.comp t shift
  exact localSmooth.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ ((periodic_periodicInscribed n f).sub_zsmul_eq m (x := u)).symm)

/-- One polygonal mesh gives periodic smooth approximants uniformly close in position
and in parameter derivative at every time, including both sides of the seam. -/
theorem eventually_periodicInscribed_close {F : ℝ × ℝ → V} (hF : ContDiff ℝ ∞ F)
    (per : ∀ t ∈ Icc (0:ℝ) 1, Periodic (fun u ↦ F (t,u)) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      let f := fun u ↦ F (t,u)
      let P := periodicInscribed n f
      ‖P x-f x‖ < ε ∧ ‖deriv P x-deriv f x‖ < ε := by
  let H (x : ℝ × ℝ) := F (x.1,3*x.2-1)
  have smooth : ContDiff ℝ ∞ H :=
    hF.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  obtain ⟨N,bound⟩ := eventually_atTop.mp (eventually_inscribed_close smooth hε)
  filter_upwards [eventually_ge_atTop N] with n hn t ht x hx
  let f := fun u ↦ F (t,u)
  let g := fun u ↦ H (t,u)
  let j := fun u : ℝ ↦ (u+1)/3
  let A := (unitMesh (3*n+2)).inscribed g (3*n+2)
  have dj : HasDerivAt j (1/3) x := ((hasDerivAt_id x).add_const 1).div_const 3
  have inU : j x ∈ Icc (0:ℝ) 1 := by
    dsimp only [j]; constructor <;> linarith only [hx.1,hx.2]
  have est := bound (3*n+2) (by omega) t ht (j x) inU
  have eq : g ∘ j = f := by
    funext y
    exact congrArg (fun z ↦ F (t,z)) (show 3*((y+1)/3)-1 = y by ring)
  have geom := germ_periodicInscribed n f (per t ht) hx
  have near : periodicInscribed n f =ᶠ[𝓝 x] A ∘ j := geom
  have da : DifferentiableAt ℝ A (j x) :=
    ((unitMesh (3*n+2)).contDiff_arc _ _).differentiable (by decide) _
  have dg : DifferentiableAt ℝ g (j x) :=
    (smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) _
  change ‖periodicInscribed n f x-f x‖ < ε ∧ ‖deriv (periodicInscribed n f) x-deriv f x‖ < ε
  rw [near.eq_of_nhds,near.deriv_eq,← eq,(da.hasDerivAt.scomp x dj).deriv,
    (dg.hasDerivAt.scomp x dj).deriv,← smul_sub,norm_smul]
  refine ⟨est.1,?_⟩
  calc
    _ ≤ 1*‖deriv A (j x)-deriv g (j x)‖ :=
      mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
    _ < ε := by simpa only [one_mul] using est.2

end RoundedMesh

/-- Uniform periodic approximation of every moving annular core of the given ambient isotopy. -/
theorem AmbientIsotopy.eventually_periodic_annular_cores_close {k l : ℕ}
    (I : AmbientIsotopy) (G : RibbonSurface k l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Fin G.annuli, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      let f := fun u ↦ I.movingCore G (.inr a) (t,u)
      let P := RoundedMesh.periodicInscribed n f
      ‖P x-f x‖ < ε ∧ ‖deriv P x-deriv f x‖ < ε := by
  apply eventually_all.mpr
  intro a
  apply RoundedMesh.eventually_periodicInscribed_close (I.contDiff_movingCore G (.inr a)) _ hε
  intro t _ u
  exact congrArg (fun p ↦ I.forward (t,p)) ((G.annulus a).periodic (1/2) (by norm_num) u)

end

end Turaev94.RibbonGraphs
