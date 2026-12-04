/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.MatchedFraming
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Direction at the common boundary of blackboard charts

The transition between the projected charts has positive determinant. At the
boundary its angular column is tangent to the boundary, and its inward
radial column points into the second chart. This determines the degree of
the angular change of coordinates, including for an upper boundary.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Annulus

open KirbyCalculus Set Function Filter Topology Real
open scoped ContDiff

private abbrev Plane := ℝ × ℝ

private theorem columns (L : Plane →L[ℝ] Plane) (x : Plane) :
    L x = x.1 • L (1,0) + x.2 • L (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

private theorem area_map (L : Plane →L[ℝ] Plane) (x y : Plane) :
    pictureArea (L x) (L y) = pictureArea (L (1,0)) (L (0,1)) * pictureArea x y := by
  rw [columns L x,columns L y]
  simp [pictureArea]
  ring

private theorem area_picture_pos (A : Annulus) (bb : A.IsBlackboard) {p : Plane} (hp : p ∈ unitSquare) :
    let L := fderiv ℝ (picture ∘ A.param) p
    0 < pictureArea (L (1,0)) (L (0,1)) := by
  let P : Space →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have he := (P.hasFDerivAt.comp p (A.smooth.differentiable (by simp) p).hasFDerivAt).fderiv
  change fderiv ℝ (picture ∘ A.param) p = _ at he
  dsimp only
  rw [he]
  exact bb p hp

private theorem eventually_sheet (B : Annulus) {v : Plane} (hv : v ∈ unitSquare) {V : Set Plane}
    (op : IsOpen V) (inside : v ∈ V) : ∀ᶠ x in 𝓝 (B.param v), x ∈ B.support →
      ∃ y ∈ V, y.2 ∈ Icc (0 : ℝ) 1 ∧ B.param y = x := by
  let shift (k : ℤ) (y : Plane) := (y.1+k • (1 : ℝ),y.2)
  let W := ⋃ k : ℤ, shift k ⁻¹' V
  have openW : IsOpen W := isOpen_iUnion fun k ↦ op.preimage (by unfold shift; fun_prop)
  have closed : IsClosed (B.param '' (unitSquare \ W)) := (((isCompact_Icc.prod isCompact_Icc).diff openW).image B.smooth.continuous).isClosed
  have good : B.param v ∉ B.param '' (unitSquare \ W) := by
    rintro ⟨u,hu,he⟩
    obtain ⟨k,hk⟩ := B.exists_angular_shift_of_param_eq hv hu.1 he
    exact hu.2 (mem_iUnion.mpr ⟨k,show shift k u ∈ V from (show shift k u = v from hk).symm ▸ inside⟩)
  filter_upwards [closed.isOpen_compl.mem_nhds good] with x hx
  rintro ⟨u,hu,rfl⟩
  have mem : u ∈ W := by_contra fun no ↦ hx ⟨u,⟨hu,no⟩,rfl⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp mem
  exact ⟨shift k u,hk,hu.2,(B.periodic _ hu.2).zsmul k _⟩

private theorem boundary_sign_at_zero (A B : Annulus) (bbA : A.IsBlackboard) (bbB : B.IsBlackboard)
    (sup : A.support ⊆ B.support) (e : Icc (0 : ℝ) 1) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (normalized : f 0 ∈ Icc (0 : ℝ) 1)
    (atEdge : ∀ s, B.param (f s,e) = A.param (s,0)) :
    (e.val = 0 → 0 < deriv f 0) ∧ (e.val = 1 → deriv f 0 < 0) := by
  let u : Plane := (0,0)
  let v : Plane := (f 0,e)
  have hu : u ∈ unitSquare := ⟨⟨le_rfl,zero_le_one⟩,le_rfl,zero_le_one⟩
  have hv : v ∈ unitSquare := ⟨normalized,e.property⟩
  let a := picture ∘ A.param
  let b := picture ∘ B.param
  have ha : ContDiff ℝ ∞ a := (contDiff_fst.prodMk contDiff_snd.snd).comp A.smooth
  have hb : ContDiff ℝ ∞ b := (contDiff_fst.prodMk contDiff_snd.snd).comp B.smooth
  obtain ⟨E,hE⟩ := B.isInvertible_fderiv_picture bbB hv
  have de := (hb.differentiable (by simp) v).hasFDerivAt
  change E.toContinuousLinearMap = fderiv ℝ b v at hE
  rw [← hE] at de
  let H := hb.contDiffAt.toOpenPartialHomeomorph b de (by simp)
  have src : v ∈ H.source := hb.contDiffAt.mem_toOpenPartialHomeomorph_source de (by simp)
  have eq : b v = a u := congrArg picture (atEdge 0)
  have target : a u ∈ H.target := eq ▸ H.map_source src
  let h := H.symm ∘ a
  have val : h u = v := by change H.symm (a u) = v; rw [← eq]; exact H.left_inv src
  have hg : ContDiffAt ℝ ∞ h u := by
    apply ContDiffAt.comp u _ ha.contDiffAt
    apply H.contDiffAt_symm target (f₀' := E)
    · change HasFDerivAt b E.toContinuousLinearMap (h u)
      rwa [val]
    · exact hb.contDiffAt
  let D := fderiv ℝ h u
  let L := fderiv ℝ b v
  have composite : fderiv ℝ a u = L.comp D := by
    have ev : a =ᶠ[𝓝 u] b ∘ h := by
      filter_upwards [ha.continuous.continuousAt.eventually (H.open_target.mem_nhds target)] with z hz
      exact (H.right_inv hz).symm
    rw [ev.fderiv_eq,fderiv_comp u (hb.differentiable (by simp) _) (hg.differentiableAt (by simp)),val]
  have det : 0 < pictureArea (D (1,0)) (D (0,1)) := by
    have hA := A.area_picture_pos bbA hu
    change 0 < pictureArea (fderiv ℝ a u _) (fderiv ℝ a u _) at hA
    rw [composite] at hA
    change 0 < pictureArea (L (D (1,0))) (L (D (0,1))) at hA
    rw [area_map] at hA
    exact pos_of_mul_pos_right hA (B.area_picture_pos bbB hv).le
  have angle : D (1,0) = (deriv f 0,0) := by
    let g (s : ℝ) : Plane := (f s,e)
    have op : ∀ᶠ s in 𝓝 (0 : ℝ), g s ∈ H.source :=
      (hf.continuous.prodMk continuous_const).continuousAt.eventually (H.open_source.mem_nhds src)
    have ev : (fun s ↦ h (s,0)) =ᶠ[𝓝 (0 : ℝ)] g := by
      filter_upwards [op] with s hs
      change H.symm (picture (A.param (s,0))) = g s
      rw [← atEdge s]
      exact H.left_inv hs
    have dh := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s,(0 : ℝ))) 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have dg := ((hf.differentiable (by simp) 0).hasDerivAt).prodMk (hasDerivAt_const (0 : ℝ) e.val)
    exact ((dh.congr_of_eventuallyEq ev.symm).unique dg)
  let k (t : ℝ) := (h (0,t)).2
  have dk : HasDerivAt k (D (0,1)).2 0 :=
    ((hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((0 : ℝ),s)) 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))).snd
  have k₀ : k 0 = e := congrArg Prod.snd val
  have bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), k t ∈ Icc (0 : ℝ) 1 := by
    have lim : Tendsto (fun t : ℝ ↦ A.param (0,t)) (𝓝[>] 0) (𝓝 (B.param v)) := by
      rw [atEdge 0]
      exact ((A.smooth.continuous.comp (continuous_const.prodMk continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [lim.eventually (B.eventually_sheet hv H.open_source src),Ioo_mem_nhdsGT zero_lt_one] with t ht hit
    obtain ⟨w,hw,lev,point⟩ := ht (sup ⟨(0,t),⟨hu.1,Ioo_subset_Icc_self hit⟩,rfl⟩)
    change (H.symm (picture (A.param (0,t)))).2 ∈ _
    rw [← point,show H.symm (picture (B.param w)) = w from H.left_inv hw]
    exact lev
  rw [angle] at det
  change 0 < deriv f 0 * (D (0,1)).2 - 0 * (D (0,1)).1 at det
  rw [zero_mul,sub_zero] at det
  constructor
  · intro he
    have nonneg : 0 ≤ (D (0,1)).2 := by
      apply ge_of_tendsto dk.tendsto_slope_zero_right
      filter_upwards [bound,self_mem_nhdsWithin] with t ht pos
      rw [zero_add,k₀,he,sub_zero,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt pos)) ht.1
    exact pos_of_mul_pos_left det nonneg
  · intro he
    have nonpos : (D (0,1)).2 ≤ 0 := by
      apply le_of_tendsto dk.tendsto_slope_zero_right
      filter_upwards [bound,self_mem_nhdsWithin] with t ht pos
      rw [zero_add,k₀,he,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt pos)) (sub_nonpos.mpr ht.2)
    exact neg_of_mul_pos_left det nonpos

/-- The two distinguished boundary parametrizations, read in their induced
directions, differ by a positive degree-one change of angle. The first chart
is presented with increasing core direction. -/
theorem exists_directedBoundary_reparametrization (A B : Annulus)
    (bbA : A.IsBlackboard) (bbB : B.IsBlackboard) (inc : A.increasing = true)
    (sup : A.support ⊆ B.support) (bd : A.directedBoundary = B.directedBoundary) :
    ∃ r : AngularReparametrization, ∀ t,
      B.radianCircle B.directedBoundaryLevel (if B.increasing then r.angle t else -(r.angle t)) =
        A.radianCircle A.directedBoundaryLevel t := by
  let e := B.directedBoundaryLevel
  obtain ⟨rev,r,eq⟩ := (A.regularSpatialLoop A.directedBoundaryLevel).exists_reparametrization_of_range_eq
    (B.regularSpatialLoop e) (A.range_radianCircle_directedBoundaryLevel.trans
      (bd.trans B.range_radianCircle_directedBoundaryLevel.symm))
  let g (s : ℝ) := r.angle (2*π*s)/(2*π)
  have hg : ContDiff ℝ ∞ g := (r.smooth.comp (contDiff_const.mul contDiff_id)).div_const _
  have dg : 0 < deriv g 0 := by
    have d := (((r.smooth.differentiable (by simp) ((2*π)*(0:ℝ))).hasDerivAt).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul (2*π))).div_const (2*π)
    rw [show deriv g 0 = _ from d.deriv]
    simpa [two_pi_pos.ne'] using r.regular 0
  let f (s : ℝ) := if rev then -(g s) else g s
  have hf : ContDiff ℝ ∞ f := by cases rev <;> simp [f,hg,hg.neg]
  let k := toIcoDiv zero_lt_one 0 (f 0)
  let l (s : ℝ) := f s - k • (1 : ℝ)
  have norm : l 0 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one (f 0))
  have he (s : ℝ) : B.param (l s,e) = A.param (s,0) := by
    have shift : B.param (l s,e) = B.param (f s,e) := (B.periodic _ e.property).sub_zsmul_eq k
    rw [shift]
    have h := eq (2*π*s)
    change B.param ((if rev then -(r.angle _) else r.angle _)/(2*π),e.val) =
      A.param ((2*π*s)/(2*π),A.directedBoundaryLevel.val) at h
    cases rev <;> simpa [f,g,neg_div,directedBoundaryLevel,inc,Base.coordinate,two_pi_pos.ne'] using h
  have sign := A.boundary_sign_at_zero B bbA bbB sup e l (hf.sub contDiff_const) norm he
  have compatible : rev = !B.increasing := by
    cases rr : rev <;> cases bi : B.increasing <;> try rfl
    · have bad := sign.2 (by simp [e,directedBoundaryLevel,bi,Base.coordinate])
      simp only [l,f,rr,Bool.false_eq_true,↓reduceIte,deriv_sub_const] at bad
      exact (dg.asymm bad).elim
    · have bad := sign.1 (by simp [e,directedBoundaryLevel,bi,Base.coordinate])
      simp only [l,f,rr,↓reduceIte,deriv.fun_neg,deriv_sub_const,Left.neg_pos_iff] at bad
      exact (dg.asymm bad).elim
  refine ⟨r,fun t ↦ ?_⟩
  have h := eq t
  cases bi : B.increasing <;> simp [bi] at compatible <;> subst rev <;> exact h

end Turaev94.RibbonGraphs.Annulus
