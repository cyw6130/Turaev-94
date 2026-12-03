/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
public import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Regular branches parametrized by height

At an interior point of nonzero height velocity, inverting height gives a local
branch whose abscissa has derivative equal to the ratio of the two projected
velocities. Different branches may have the same abscissa at the central level.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter
open scoped Topology

variable {k l : ℕ} (G : RibbonSurface k l)

/-- Horizontal velocity per unit of vertical velocity at a core point. -/
noncomputable def heightSlope (p : G.CorePoint) : ℝ := (G.tangent p).1 / (G.tangent p).2

/-- A regular height inverse and the first derivative of its abscissa, with the
interval constraint on a band and the unrestricted angular lift on an annulus. -/
theorem exists_regular_height_branch (p : G.CorePoint) (inter : G.InteriorParameter p)
    (reg : (G.tangent p).2 ≠ 0) :
    let z := (G.location p).2
    let h := G.heightFunction p.1
    ∃ f : ℝ → ℝ, f z = p.2.val ∧ ContinuousAt f z ∧
      HasDerivAt (fun w ↦ (G.projectedCore p.1 (f w)).1) (G.heightSlope p) z ∧
      (∀ᶠ u in 𝓝 p.2.val, f (h u) = u) ∧
      ∀ᶠ w in 𝓝 z, h (f w) = w ∧ G.AdmissibleParameter p.1 (f w) ∧
        (deriv (G.projectedCore p.1) (f w)).2 ≠ 0 ∧
        (0 < G.direction p.1 * (deriv (G.projectedCore p.1) (f w)).2 ↔
         0 < G.direction p.1 * (G.tangent p).2) := by
  let h := G.heightFunction p.1
  let z := (G.location p).2
  have dh : HasStrictDerivAt h (G.tangent p).2 p.2.val :=
    G.deriv_heightFunction p ▸ (G.contDiff_projectedCore p.1).snd.hasStrictDerivAt (by decide)
  let f := dh.localInverse _ _ _ reg
  have df : HasDerivAt f (G.tangent p).2⁻¹ z := (dh.to_localInverse reg).hasDerivAt
  have left := dh.eventually_left_inverse reg
  have fz : f z = p.2.val := left.self_of_nhds
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val
    ((G.contDiff_projectedCore p.1).differentiable (by decide) p.2.val).hasDerivAt
  have abscissa : HasDerivAt (fun w ↦ (G.projectedCore p.1 (f w)).1) (G.heightSlope p) z := by
    have dx' : HasDerivAt (fun u ↦ (G.projectedCore p.1 u).1) (G.tangent p).1 (f z) := fz ▸ dx
    rw [heightSlope,div_eq_mul_inv]
    exact dx'.comp z df
  have adm : ∀ᶠ u in 𝓝 p.2.val, G.AdmissibleParameter p.1 u := by
    obtain ⟨r | a,v⟩ := p
    · exact Icc_mem_nhds inter.1 inter.2
    · exact Eventually.of_forall fun _ ↦ trivial
  let v u := (deriv (G.projectedCore p.1) u).2
  have hc : Continuous v := (contDiff_infty_iff_deriv.mp (G.contDiff_projectedCore p.1)).2.continuous.snd
  let d := G.direction p.1
  have dn : d ≠ 0 := by
    obtain ⟨r | a,t⟩ := p <;> dsimp [d,direction] <;> split <;> norm_num
  have sign : ∀ᶠ u in 𝓝 p.2.val, 0 < d * v u ↔ 0 < d * v p.2.val := by
    have cv : Continuous (fun u ↦ d * v u) := continuous_const.mul hc
    rcases lt_or_gt_of_ne (mul_ne_zero dn reg) with hn | hp
    · exact (cv.continuousAt.eventually_lt continuousAt_const hn).mono
        fun _ hu ↦ iff_of_false hu.not_gt hn.not_gt
    · exact (continuousAt_const.eventually_lt cv.continuousAt hp).mono fun _ hu ↦ iff_of_true hu hp
  have near := adm.and ((hc.continuousAt.eventually_ne reg).and sign)
  have toParam : Tendsto f (𝓝 z) (𝓝 p.2.val) := fz ▸ df.continuousAt
  exact ⟨f,fz,df.continuousAt,abscissa,left,(dh.eventually_right_inverse reg).and
    (toParam.eventually near)⟩

/-- Compactness excludes other branches near a level covered by local inverses.
The exhaustion uses the three-dimensional cores and also applies to crossings. -/
theorem eventually_height_branches_exhaust {ι : Type*} {z : ℝ} (point : ι → G.CorePoint)
    (cover : ∀ q : G.CorePoint, (G.location q).2 = z → ∃ i, point i = q)
    (f : ι → ℝ → ℝ) (left : ∀ i, ∀ᶠ u in 𝓝 (point i).2.val,
      f i (G.heightFunction (point i).1 u) = u) :
    ∀ᶠ w in 𝓝 z, ∀ p : G.CorePoint, (G.location p).2 = w →
      ∃ i, G.coreCurve p.1 p.2.val = G.coreCurve (point i).1 (f i w) := by
  let J := Icc (0 : ℝ) 1
  let height (r : G.Strand) (v : J) := G.heightFunction r v.val
  have near (r : G.Strand) : ∀ᶠ w in 𝓝 z, ∀ v : J, height r v = w →
      ∃ i, G.coreCurve r v.val = G.coreCurve (point i).1 (f i (height r v)) := by
    have closed : IsClosedMap (height r) :=
      ((G.contDiff_projectedCore r).snd.continuous.comp continuous_subtype_val).isClosedMap
    apply closed.eventually_nhds_fiber
    intro v hv
    let adm := G.admissibleParameter_of_mem_Icc r v.property
    let p := G.corePointAt r v.val adm
    have hz : (G.location p).2 = z := (congrArg Prod.snd (G.location_corePointAt r v adm)).trans hv
    obtain ⟨i,hi⟩ := cover p hz
    obtain ⟨j,hj,shift,_⟩ := G.exists_coreParam_shift r v adm
    have takeShift : Tendsto (fun a : J ↦ a.val + j) (𝓝 v) (𝓝 p.2.val) :=
      hj ▸ (continuous_subtype_val.add continuous_const).continuousAt
    have inverse := left i
    rw [hi] at inverse
    filter_upwards [takeShift.eventually inverse] with a ha
    refine ⟨i,?_⟩
    rw [hi, show height r a = G.heightFunction r (a.val + j) from
      (congrArg (fun x : Space ↦ x.2.2) (shift a)).symm]
    exact (shift a).symm.trans (congrArg (G.coreCurve r) ha.symm)
  filter_upwards [eventually_all.mpr near] with w hw p hp
  exact hp ▸ hw p.1 ⟨p.2.val,G.coreParam_mem_Icc p⟩ hp

end Turaev94.RibbonGraphs.RibbonSurface
