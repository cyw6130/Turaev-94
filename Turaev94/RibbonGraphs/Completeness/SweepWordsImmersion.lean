/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.PeriodicPolygonalCore

/-!
# Projected immersion during the individual vertex sweeps

Moving the two endpoints of a chord by at most δ changes its velocity by at
most 2δ divided by the mesh step. This bound also holds on the rounded arc.
For a smooth movie of immersed projections, choose the spatial mesh first.
A time increment depending on that mesh then allows arbitrary independent
interpolation fractions at its vertices, including every single-vertex sweep.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RoundedMesh

open Set Filter Function
open scoped ContDiff Topology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Taking a linear image commutes with rounding all vertices. -/
theorem map_arc (M : RoundedMesh) (L : V →L[ℝ] W) (p : ℕ → V) (n : ℕ) (u : ℝ) :
    L (M.arc p n u) = M.arc (L ∘ p) n u := by
  induction n with
  | zero => simp only [arc, velocity, map_add, map_smul, map_sub, Function.comp_apply]
  | succ n ih => simp only [arc, map_add, map_smul, map_sub, ih, velocity, Function.comp_apply]

private theorem arc_sub (M : RoundedMesh) (p q : ℕ → V) (n : ℕ) (u : ℝ) :
    M.arc (q - p) n u = M.arc q n u - M.arc p n u := by
  have vel (i : ℕ) : M.velocity (q - p) i = M.velocity q i - M.velocity p i := by
    simp only [velocity, Pi.sub_apply, smul_sub]
    abel
  induction n with
  | zero => simp only [arc, vel, Pi.sub_apply, smul_sub]; abel
  | succ n ih => simp only [arc, vel, ih, smul_sub]; abel

/-- Uniform vertex displacement controls the change of velocity even in the
rounding windows, including their endpoints. -/
theorem norm_deriv_arc_sub_deriv_arc_le (M : RoundedMesh) (p q : ℕ → V) {n : ℕ}
    {δ u : ℝ} (hu : u ∈ Icc 0 (M.knot (n+1))) (bound : ∀ i ≤ n+1, ‖q i - p i‖ ≤ δ) :
    ‖deriv (M.arc q n) u - deriv (M.arc p n) u‖ ≤ 2 * δ / M.step := by
  have hd := deriv_fun_sub ((M.contDiff_arc q n).differentiable (by decide) u)
    ((M.contDiff_arc p n).differentiable (by decide) u)
  rw [← hd, ← funext (M.arc_sub p q n)]
  have est := M.norm_deriv_arc_sub_le (q-p) n (v := 0) (ε := 2*δ/M.step) hu
  simp only [sub_zero] at est
  apply est
  intro i hi _ _
  rw [velocity, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr M.step_pos.le),
    ← div_eq_inv_mul, div_le_div_iff_of_pos_right M.step_pos]
  exact (norm_sub_le ..).trans (by
    change ‖q (i+1)-p (i+1)‖ + ‖q i-p i‖ ≤ 2*δ
    linarith only [bound (i+1) (by omega), bound i (by omega)])

/-- On every sufficiently fine mesh there is a uniform time increment for which
all partially moved polygons of a regular projected movie are immersed. Each
vertex independently ranges over its straight segment between the samples,
with an additional positive tolerance for perturbing the vertex positions. -/
theorem eventually_exists_time_step_immersed
    {F : ℝ × ℝ → V} (hF : ContDiff ℝ ∞ F)
    (regular : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, AmbientIsotopy.strandDeriv F (t,u) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ η > (0:ℝ), ∃ ρ > (0:ℝ),
      ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, dist t s < η →
      ∀ (a : ℕ → unitInterval) (q : ℕ → V),
        (∀ i ≤ n+1, let u := (unitMesh n).knot i
                    ‖q i - AffineMap.lineMap (F (t,u)) (F (s,u)) (a i : ℝ)‖ ≤ ρ) →
        ∀ u ∈ Icc (0:ℝ) 1, deriv ((unitMesh n).arc q n) u ≠ 0 := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have nonempty : K.Nonempty := ⟨(0,0), by simp [K]⟩
  obtain ⟨x,hx,minimum⟩ := compact.exists_isMinOn nonempty
    (AmbientIsotopy.contDiff_strandDeriv hF).continuous.norm.continuousOn
  let c := ‖AmbientIsotopy.strandDeriv F x‖
  have pos : 0 < c := norm_pos_iff.mpr (regular x.1 hx.1 x.2 hx.2)
  filter_upwards [eventually_inscribed_close hF (show 0 < c/4 by positivity)] with n fine
  let M := unitMesh n
  let δ := c*M.step/8
  have small : 0 < δ := by dsimp only [δ]; positivity [M.step_pos]
  obtain ⟨η,hη,time⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous hF.continuous.continuousOn) δ small
  refine ⟨η,hη,δ,small,?_⟩
  intro t ht s hs close a q noise u hu
  let p := fun i ↦ F (t,M.knot i)
  let interpolant := fun i ↦ AffineMap.lineMap (p i) (F (s,M.knot i)) (a i : ℝ)
  have last : M.knot (n+1) = 1 := unitMesh_last n
  have interpolated : ∀ i ≤ n+1, ‖interpolant i - p i‖ ≤ δ := by
    intro i hi
    have within : M.knot i ∈ Icc (0:ℝ) 1 := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) M.step_pos.le, ?_⟩
      rw [← last]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) M.step_pos.le
    have limit := time (s,M.knot i) ⟨hs,within⟩ (t,M.knot i) ⟨ht,within⟩
      (by rwa [dist_prod_same_right, dist_comm])
    rw [dist_eq_norm] at limit
    change ‖AffineMap.lineMap (p i) _ (a i : ℝ) - p i‖ ≤ δ
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (a i).property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a i).property.2).trans limit.le
  have moved (i : ℕ) (hi : i ≤ n+1) : ‖q i - p i‖ ≤ δ + δ :=
    (norm_sub_le_norm_sub_add_norm_sub (q i) (interpolant i) (p i)).trans
      (add_le_add (noise i hi) (interpolated i hi))
  have perturb := M.norm_deriv_arc_sub_deriv_arc_le p q (last.symm ▸ hu) moved
  have scale : 2*(δ+δ)/M.step = c/2 := by dsimp only [δ]; field_simp [M.step_pos.ne']; ring
  rw [scale] at perturb
  have near : ‖deriv (M.arc p n) u - AmbientIsotopy.strandDeriv F (t,u)‖ < c/4 :=
    (fine t ht u hu).2
  change deriv (M.arc q n) u ≠ 0
  intro zero
  have triangle := norm_sub_le_norm_sub_add_norm_sub (deriv (M.arc q n) u)
    (deriv (M.arc p n) u) (AmbientIsotopy.strandDeriv F (t,u))
  simp only [zero, zero_sub, norm_neg] at triangle perturb
  have lower : c ≤ ‖AmbientIsotopy.strandDeriv F (t,u)‖ := isMinOn_iff.mp minimum (t,u) ⟨ht,hu⟩
  linarith only [triangle, perturb, near, lower, pos]

/-- The picture of the spatially rounded polygon is immersed at every intermediate
vertex position. Spatial targets may vary within the stated tolerance in the
picture plane. -/
theorem eventually_exists_time_step_picture_immersed {F : ℝ × ℝ → Space} (hF : ContDiff ℝ ∞ F)
    (regular : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      AmbientIsotopy.strandDeriv (picture ∘ F) (t,u) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ η > (0:ℝ), ∃ ρ > (0:ℝ),
      ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, dist t s < η →
      ∀ (a : ℕ → unitInterval) (q : ℕ → Space),
        (∀ i ≤ n+1, let u := (unitMesh n).knot i
                    ‖picture (q i) - picture (AffineMap.lineMap (F (t,u)) (F (s,u)) (a i : ℝ))‖ ≤ ρ) →
        ∀ u ∈ Icc (0:ℝ) 1, deriv (picture ∘ (unitMesh n).arc q n) u ≠ 0 := by
  let L : Space →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have smooth : ContDiff ℝ ∞ (L ∘ F) := L.contDiff.comp hF
  filter_upwards [eventually_exists_time_step_immersed smooth regular] with n hn
  obtain ⟨η,hη,ρ,hρ,sweep⟩ := hn
  refine ⟨η,hη,ρ,hρ,?_⟩
  intro t ht s hs close a q targets u hu
  have eq : picture ∘ (unitMesh n).arc q n = (unitMesh n).arc (L ∘ q) n :=
    funext ((unitMesh n).map_arc L q n)
  rw [eq]
  apply sweep t ht s hs close a _ _ u hu
  intro i hi
  have move := targets i hi
  change ‖L (q i) - L (AffineMap.lineMap _ _ _)‖ ≤ ρ at move
  simpa only [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, Function.comp_apply]
    using move

private theorem deriv_ne_zero_of_periodic {f : ℝ → V} (per : Periodic f 1)
    (nonzero : ∀ u ∈ Ico (0:ℝ) 1, deriv f u ≠ 0) (u : ℝ) : deriv f u ≠ 0 := by
  have dp : Periodic (deriv f) 1 := fun v ↦ (deriv_comp_add_const f 1 v).symm.trans
    (congrArg (fun g : ℝ → V ↦ deriv g v) (funext per))
  have h := nonzero _ (toIcoMod_mem_Ico' (zero_lt_one : (0:ℝ) < 1) u)
  exact (dp.sub_zsmul_eq (toIcoDiv zero_lt_one 0 u) (x := u)) ▸ h

/-- The periodic polygon stays immersed on every lift, including the seam.
The vertex displacement bound is tested on the same tripled mesh used in
`periodicInscribed`. Only its samples enter the rounded curve. -/
theorem eventually_exists_time_step_periodic_picture_immersed
    {F : ℝ × ℝ → Space} (hF : ContDiff ℝ ∞ F)
    (period : ∀ t ∈ Icc (0:ℝ) 1, Periodic (fun u ↦ F (t,u)) 1)
    (regular : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Ico (0:ℝ) 1,
      AmbientIsotopy.strandDeriv (picture ∘ F) (t,u) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ η > (0:ℝ), ∃ ρ > (0:ℝ),
      ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, dist t s < η →
      ∀ (a : ℕ → unitInterval) (q : ℝ → Space), Periodic q 1 →
        (∀ i ≤ 3*n+2+1, let u := 3*(unitMesh (3*n+2)).knot i-1
                        ‖picture (q u) - picture (AffineMap.lineMap (F (t,u)) (F (s,u)) (a i : ℝ))‖ ≤ ρ) →
        ∀ u : ℝ, deriv (picture ∘ periodicInscribed n q) u ≠ 0 := by
  let H (x : ℝ × ℝ) := F (x.1, 3*x.2-1)
  have smooth : ContDiff ℝ ∞ H :=
    hF.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have proj : ContDiff ℝ ∞ picture := contDiff_fst.prodMk contDiff_snd.snd
  have nonzero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : ℝ) :
      AmbientIsotopy.strandDeriv (picture ∘ H) (t,v) ≠ 0 := by
    let f (w : ℝ) := picture (F (t,w))
    have sf : ContDiff ℝ ∞ f := proj.comp (hF.comp (contDiff_const.prodMk contDiff_id))
    have df := (sf.differentiable (by decide) (3*v-1)).hasDerivAt
    have dw : HasDerivAt (fun w : ℝ ↦ 3*w-1) 3 v := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id v).const_mul 3).sub_const 1)
    have per : Periodic f 1 := fun w ↦ congrArg picture (period t ht w)
    change deriv (f ∘ (fun w : ℝ ↦ 3*w-1)) v ≠ 0
    rw [(df.scomp v dw).deriv]
    exact smul_ne_zero (by norm_num) (deriv_ne_zero_of_periodic per (regular t ht) _)
  obtain ⟨K,fine⟩ := eventually_atTop.mp (eventually_exists_time_step_picture_immersed smooth
    (fun t ht u _ ↦ nonzero t ht u))
  filter_upwards [eventually_ge_atTop K] with n hn
  let k := 3*n+2
  obtain ⟨η,hη,ρ,hρ,sweep⟩ := fine k (by dsimp only [k]; omega)
  refine ⟨η,hη,ρ,hρ,?_⟩
  intro t ht s hs close a q per targets
  let P (i : ℕ) := q (3*(unitMesh k).knot i-1)
  let A := picture ∘ (unitMesh k).arc P k
  let j (u : ℝ) := (u+1)/3
  have dA := (proj.comp ((unitMesh k).contDiff_arc P k)).differentiable (by decide)
  have dP := (proj.comp (contDiff_periodicInscribed n q per)).differentiable (by decide)
  apply deriv_ne_zero_of_periodic (fun u ↦ congrArg picture (periodic_periodicInscribed n q u))
  intro u hu
  have dj : HasDerivAt j (1/3) u := ((hasDerivAt_id u).add_const 1).div_const 3
  have eq : EqOn (picture ∘ periodicInscribed n q) (A ∘ j) (Ico 0 1) := by
    intro v hv
    change picture (middlePeriod n q (toIcoMod zero_lt_one 0 v)) = picture (middlePeriod n q v)
    rw [(toIcoMod_eq_self _).mpr (by simpa only [zero_add] using hv)]
  have agree := derivWithin_congr eq (eq hu)
  have unique := uniqueDiffOn_Ico 0 1 u hu
  rw [(dP u).derivWithin unique, ((dA (j u)).comp u dj.differentiableAt).derivWithin unique] at agree
  rw [agree,((dA (j u)).hasDerivAt.scomp u dj).deriv]
  apply smul_ne_zero (by norm_num)
  exact sweep t ht s hs close a P targets (j u)
    (by dsimp only [j]; constructor <;> linarith only [hu.1,hu.2])

end Turaev94.RibbonGraphs.RoundedMesh
