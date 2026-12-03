/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.ExtremaCutsBranches
public import Turaev94.RibbonGraphs.ProjectionProofs.ExtremaCutsRanges
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Signed cuts in a window about a Morse extremum

The sign of height can be reversed to treat a cap and a cup with the same
parameter calculation. The sign of the abscissa derivative orders the two
points. Their directed height velocities then determine the two colors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

private theorem exists_pair_cut {w : ℝ} {R : Set ℝ} (u v : RegularPoint G)
    (ord : (G.surface.location u.val).1 < (G.surface.location v.val).1)
    (fiber : ∀ q, (G.surface.location q).2 = w ∧ (G.surface.location q).1 ∈ R ↔
      q = u.val ∨ q = v.val) :
    ∃ M : CutContext G w R,
      M.colors = [regularColor G u.val u.property,regularColor G v.val v.property] := by
  apply CutContext.exists_of_regularPoints [u,v] _ (by simpa using ord)
  intro q
  rw [fiber]
  simp [eq_comm]

private theorem signs_of_morse_pair {σ d x u t : ℝ} (nd : d ≠ 0)
    (lo : σ * u < 0) (hi : 0 < σ * t) (nx : x ≠ 0) :
    ((0 < d * u) ↔ (0 < σ * d * x ↔ x < 0)) ∧
    ((0 < d * t) ↔ (0 < σ * d * x ↔ 0 < x)) := by
  simp only [mul_neg_iff,mul_pos_iff] at lo hi ⊢
  grind only

private theorem pair_colors {C : Type*} {σ d x u t : ℝ} (V : C) (nd : d ≠ 0)
    (lo : σ * u < 0) (hi : 0 < σ * t) (nx : x ≠ 0) :
    let U := if 0 < d*u then SignedColor.up V else .down V
    let T := if 0 < d*t then SignedColor.up V else .down V
    (if x < 0 then [T,U] else [U,T]) =
      if 0 < σ*d*x then [.down V,.up V] else [.up V,.down V] := by
  have ⟨hu,ht⟩ := signs_of_morse_pair nd lo hi nx
  dsimp only
  split_ifs <;> first | rfl | exfalso; grind only

private theorem eventually_parameter_in_window (p : G.surface.CorePoint) {R : Set ℝ}
    (closed : IsClosed R)
    (single : ∀ q : G.surface.CorePoint, (G.surface.location q).2 = (G.surface.location p).2 →
      (G.surface.location q).1 ∈ R → q = p) {a b : ℝ} (av : a < p.2.val) (vb : p.2.val < b) :
    ∀ᶠ w in 𝓝 (G.surface.location p).2, ∀ q : G.surface.CorePoint,
      (G.surface.location q).2 = w → (G.surface.location q).1 ∈ R →
        ∃ u ∈ Icc a b, ∃ h, G.surface.corePointAt p.1 u h = q := by
  apply G.surface.eventually_forall_corePoint_of_germ
  intro q hq
  by_cases mem : (G.surface.location q).1 ∈ R
  · obtain rfl := single q hq mem
    filter_upwards [Icc_mem_nhds av vb] with u hu h _
    exact ⟨u,hu,h,rfl⟩
  · have near := (G.surface.contDiff_projectedCore q.1).fst.continuous.continuousAt.preimage_mem_nhds
        (closed.isOpen_compl.mem_nhds mem)
    filter_upwards [near] with u hu h hit
    rw [G.surface.location_corePointAt] at hit
    exact (hu hit).elim

/-- For normalized height `σ * z`, the upper side of a minimum contains a
pair of opposite signed colors and the lower side is empty. -/
theorem eventually_exists_cutContext_morse_window (D : StandardProjection G)
    (p : G.surface.CorePoint) (inter : G.surface.InteriorParameter p) {a b σ : ℝ}
    (unit : σ ≠ 0) (inside : (G.surface.location p).1 ∈ Ioo a b)
    (single : ∀ q : G.surface.CorePoint, (G.surface.location q).2 = (G.surface.location p).2 →
      (G.surface.location q).1 ∈ Icc a b → q = p)
    (crit : (G.surface.tangent p).2 = 0)
    (acc : 0 < σ * deriv (deriv (G.surface.heightFunction p.1)) p.2.val) :
    let z := (G.surface.location p).2
    let V := strandColor G p.1
    let pair := if 0 < σ * G.surface.direction p.1 * (G.surface.tangent p).1 then
      [SignedColor.down V,.up V] else [.up V,.down V]
    ∀ᶠ w in 𝓝 z, w ≠ z → ∃ M : CutContext G w (Icc a b),
      M.colors = if σ * z < σ * w then pair else [] := by
  let P := G.surface
  let v := p.2.val
  let z := (P.location p).2
  let h := P.heightFunction p.1
  let x (u : ℝ) := (P.projectedCore p.1 u).1
  let H (u : ℝ) := σ * h u
  let vx := (P.tangent p).1
  let d := P.direction p.1
  have sm := P.contDiff_projectedCore p.1
  have hs : ContDiff ℝ ∞ h := sm.snd
  have derH : deriv H = fun u ↦ σ * deriv h u :=
    funext fun u ↦ deriv_const_mul σ (hs.differentiable (by decide) u)
  have accel : 0 < deriv (deriv H) v := by
    rw [derH,deriv_const_mul σ ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by decide) _)]
    exact acc
  have stat : deriv H v = 0 := by rw [derH]; exact mul_eq_zero_of_right _ ((P.deriv_heightFunction p).trans crit)
  have dx (u : ℝ) : deriv x u = (deriv (P.projectedCore p.1) u).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
      (sm.differentiable (by decide) u).hasDerivAt).deriv
  have nv : vx ≠ 0 := fun e ↦ D.regular p (Prod.ext e crit)
  have dc := sm.fst.continuous_deriv (by simp)
  have dxv : deriv x v = vx := dx v
  have sign : ∀ᶠ u in 𝓝 v, (0 < vx → 0 < deriv x u) ∧ (vx < 0 → deriv x u < 0) := by
    rcases lt_or_gt_of_ne nv with hn | hp
    · filter_upwards [dc.continuousAt.eventually_lt continuousAt_const (dxv.trans_lt hn)] with u hu
      exact ⟨fun hp ↦ (hp.asymm hn).elim,fun _ ↦ hu⟩
    · filter_upwards [continuousAt_const.eventually_lt dc.continuousAt (hp.trans_eq dxv.symm)] with u hu
      exact ⟨fun _ ↦ hu,fun hn ↦ (hp.asymm hn).elim⟩
  have adm : ∀ᶠ u in 𝓝 v, P.AdmissibleParameter p.1 u := by
    obtain ⟨r | r,t⟩ := p
    · exact Icc_mem_nhds inter.1 inter.2
    · exact Eventually.of_forall fun _ ↦ trivial
  have within : ∀ᶠ u in 𝓝 v, x u ∈ Ioo a b := sm.fst.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds inside)
  obtain ⟨l,r,lv,vr,good,neg,pos,anti,mono⟩ :=
    exists_strictAntiOn_strictMonoOn_of_morse_min (contDiff_const.mul hs) stat accel
      (adm.and (within.and sign))
  have ex := eventually_parameter_in_window p isClosed_Icc single lv vr
  have two := eventually_nhdsWithin_iff.mp
    (eventually_two_preimages_of_morse_branches lv vr (continuous_const.mul hs.continuous) anti mono)
  have scale : Tendsto (fun w : ℝ ↦ σ * w) (𝓝 z) (𝓝 (H v)) :=
    (continuous_const.mul continuous_id).continuousAt
  have dn : d ≠ 0 := by
    obtain ⟨b | j,t⟩ := p <;> dsimp [d,RibbonSurface.direction] <;> split <;> norm_num
  filter_upwards [ex,scale.eventually two] with w exhaust ht hw
  by_cases filled : σ * z < σ * w
  · rw [ite_eq_left filled]
    obtain ⟨u,hu,t,ht,eu,et,fiber⟩ := ht filled
    have ul : u ∈ Icc l r := ⟨hu.1,hu.2.le.trans vr.le⟩
    have tr : t ∈ Icc l r := ⟨lv.le.trans ht.1.le,ht.2⟩
    let pt y (hy : y ∈ Icc l r) := P.corePointAt p.1 y (good hy).1
    have vel y (hy : y ∈ Icc l r) : (P.tangent (pt y hy)).2 = deriv h y := by
      rw [P.tangent_corePointAt]
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y
        (sm.differentiable (by decide) y).hasDerivAt).deriv.symm
    have low : σ * (P.tangent (pt u ul)).2 < 0 := by rw [vel u ul,← congrFun derH u]; exact neg u hu
    have high : 0 < σ * (P.tangent (pt t tr)).2 := by rw [vel t tr,← congrFun derH t]; exact pos t ht
    let A : RegularPoint G := ⟨pt u ul,fun e ↦ low.ne (by rw [e,mul_zero])⟩
    let B : RegularPoint G := ⟨pt t tr,fun e ↦ high.ne' (by rw [e,mul_zero])⟩
    have members (q : P.CorePoint) : (P.location q).2 = w ∧ (P.location q).1 ∈ Icc a b ↔
        q = A.val ∨ q = B.val := by
      constructor
      · rintro ⟨hq,hm⟩
        obtain ⟨y,hy,had,rfl⟩ := exhaust q hq hm
        rw [P.location_corePointAt] at hq
        rcases (fiber y hy).mp (congrArg (σ * ·) hq) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact (P.location_corePointAt ..) ▸ And.intro (mul_left_cancel₀ unit eu)
            (Ioo_subset_Icc_self (good ul).2.1)
        · exact (P.location_corePointAt ..) ▸ And.intro (mul_left_cancel₀ unit et)
            (Ioo_subset_Icc_self (good tr).2.1)
    have ut := hu.2.trans ht.1
    rcases lt_or_gt_of_ne nv with xn | xp
    · have ox := strictAntiOn_of_deriv_neg (convex_Icc l r) sm.fst.continuous.continuousOn
          (fun _ hy ↦ (good (interior_subset hy)).2.2.2 xn)
      obtain ⟨M,hm⟩ := exists_pair_cut B A
        (by change (P.location (pt t tr)).1 < (P.location (pt u ul)).1
            rw [P.location_corePointAt,P.location_corePointAt]; exact ox ul tr ut)
        (fun q ↦ (members q).trans or_comm)
      refine ⟨M,hm.trans ?_⟩
      have hc := pair_colors (strandColor G p.1) dn low high nv
      dsimp only at hc
      rw [ite_eq_left xn] at hc
      exact hc
    · have ox := strictMonoOn_of_deriv_pos (convex_Icc l r) sm.fst.continuous.continuousOn
          (fun _ hy ↦ (good (interior_subset hy)).2.2.1 xp)
      obtain ⟨M,hm⟩ := exists_pair_cut A B
        (by change (P.location (pt u ul)).1 < (P.location (pt t tr)).1
            rw [P.location_corePointAt,P.location_corePointAt]; exact ox ul tr ut) members
      refine ⟨M,hm.trans ?_⟩
      have hc := pair_colors (strandColor G p.1) dn low high nv
      dsimp only at hc
      rw [ite_eq_right xp.not_gt] at hc
      exact hc
  · rw [ite_eq_right filled]
    apply CutContext.exists_of_regularPoints [] _ .nil
    intro q
    simp only [List.not_mem_nil,false_and,exists_false, false_iff]
    rintro ⟨hq,hm⟩
    obtain ⟨y,hy,had,rfl⟩ := exhaust q hq hm
    rw [P.location_corePointAt] at hq
    have ge := le_height_of_morse_branches lv.le vr.le anti mono hy
    exact hw (mul_left_cancel₀ unit (le_antisymm (le_of_not_gt filled)
      (ge.trans_eq (congrArg (σ * ·) hq))))

end Turaev94.RibbonGraphs.StandardProjection
