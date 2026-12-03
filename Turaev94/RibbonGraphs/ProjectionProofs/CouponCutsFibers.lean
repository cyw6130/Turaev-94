/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.BoundaryFibers
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The ordered core fiber along a coupon base

Positivity of the picture Jacobian forces increasing chart coordinate along
both horizontal bases. In particular, the geometric order of attached core
endpoints agrees with the slot order used to type the coupon morphism.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set Filter
open scoped Topology

/-- In a positively framed flat chart, increasing base parameter goes to the right. -/
theorem CouponFrame.Realizes.strictMonoOn_base {Q : Coupon} {F : CouponFrame}
    (flat : F.Realizes Q) (black : Q.IsBlackboard) (e : Base) :
    StrictMonoOn (fun u : ℝ ↦ (Q.param (u,e.coordinate)).1) (Icc 0 1) := by
  have ec : e.coordinate ∈ Icc (0 : ℝ) 1 := by cases e <;> norm_num [Base.coordinate]
  have base (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (Q.param (u,e.coordinate)).1 ∈ Icc F.left F.right ∧
      (Q.param (u,e.coordinate)).2.1 = F.depth ∧ (Q.param (u,e.coordinate)).2.2 = F.baseHeight e :=
    by
      have mem : Q.param (u,e.coordinate) ∈ Q.base e := ⟨u,hu,rfl⟩
      rw [flat.2 e] at mem
      exact mem
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (Q.smooth.continuous.fst.comp (continuous_id.prodMk continuous_const)).continuousOn
  rw [interior_Icc]
  intro u hu
  let v := fderiv ℝ Q.param (u,e.coordinate) (1,0)
  let w := fderiv ℝ Q.param (u,e.coordinate) (0,1)
  let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have df := (Q.smooth.differentiable (by decide) (u,e.coordinate)).hasFDerivAt
  have along := df.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u e.coordinate))
  have dx := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u along
  change 0 < deriv (fun u ↦ (Q.param (u,e.coordinate)).1) u
  rw [show deriv (fun u ↦ (Q.param (u,e.coordinate)).1) u = v.1 from dx.deriv]
  have dz : v.2.2 = 0 := by
    apply (Z.hasFDerivAt.comp_hasDerivAt u along).unique
    apply (hasDerivAt_const u (F.baseHeight e)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with y hy
    exact (base y hy).2.2
  let h (y : ℝ) := (Q.param (u,y)).2.2
  have dh : HasDerivAt h w.2.2 e.coordinate := Z.hasFDerivAt.comp_hasDerivAt _
    (df.comp_hasDerivAt _ ((hasDerivAt_const _ u).prodMk (hasDerivAt_id _)))
  have range (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : h y ∈ Icc F.bottom F.top := by
    have mem : Q.param (u,y) ∈ Q.support := ⟨(u,y),⟨Ioo_subset_Icc_self hu,hy⟩,rfl⟩
    rw [flat.1] at mem
    exact mem.1.2
  have he : h e.coordinate = F.baseHeight e := (base u (Ioo_subset_Icc_self hu)).2.2
  have nonneg : 0 ≤ w.2.2 := by
    have lim := hasDerivAt_iff_tendsto_slope_left_right.mp dh
    cases e with
    | bottom =>
      apply ge_of_tendsto lim.2
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with y hy
      exact (slope_nonneg_iff_of_le hy.1.le).mpr (he ▸ (range y (Ioo_subset_Icc_self hy)).1)
    | top =>
      apply ge_of_tendsto lim.1
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with y hy
      rw [slope_comm]
      exact (slope_nonneg_iff_of_le hy.2.le).mpr (he ▸ (range y (Ioo_subset_Icc_self hy)).2)
  have det := black (u,e.coordinate) ⟨Ioo_subset_Icc_self hu,ec⟩
  change 0 < v.1*w.2.2-v.2.2*w.1 at det
  rw [dz,zero_mul,sub_zero] at det
  exact pos_of_mul_pos_left det nonneg

namespace RibbonSurface

variable {k l : ℕ} (P : RibbonSurface k l)

/-- The actual endpoint attached to the indicated coupon slot. -/
noncomputable def couponCorePoint (q : Fin P.coupons) (e : Base) (i : Fin (P.arity q e)) :=
  P.endCorePoint (P.ends.symm (.coupon q e i))

theorem couponCorePoint_mem_attachment (q : Fin P.coupons) (e : Base) (i : Fin (P.arity q e)) :
    let p := P.couponCorePoint q e i
    ∃ u ∈ Icc (P.interval q e i).left (P.interval q e i).right,
      (P.coupon q).param (u,e.coordinate) = P.coreCurve p.1 p.2.val := by
  let a := P.ends.symm (.coupon q e i)
  have mem : P.coreCurve (P.endCorePoint a).1 (P.endCorePoint a).2 ∈ (P.band a.1).base a.2 :=
    ⟨1/2,by norm_num,rfl⟩
  rw [P.base_eq,show P.ends (a.1,a.2) = .coupon q e i from P.ends.apply_symm_apply _] at mem
  exact mem

end RibbonSurface

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} (D : StandardProjection G)

theorem couponCorePoint_location (q : Fin G.surface.coupons) (e : Base) (i : Fin (G.surface.arity q e)) :
    let F := D.frame q
    let p := G.surface.couponCorePoint q e i
    (G.surface.location p).1 ∈ Ioo F.left F.right ∧ (G.surface.location p).2 = F.baseHeight e := by
  let P := G.surface
  let Q := P.coupon q
  let F := D.frame q
  let A := P.interval q e i
  obtain ⟨u,hu,eq⟩ := P.couponCorePoint_mem_attachment q e i
  have inside : u ∈ Ioo (0 : ℝ) 1 := ⟨A.left_pos.trans_le hu.1,hu.2.trans_lt A.right_lt_one⟩
  have base (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      (Q.param (y,e.coordinate)).1 ∈ Icc F.left F.right ∧
      (Q.param (y,e.coordinate)).2.1 = F.depth ∧ (Q.param (y,e.coordinate)).2.2 = F.baseHeight e :=
    by
      have mem : Q.param (y,e.coordinate) ∈ (P.coupon q).base e := ⟨y,hy,rfl⟩
      rw [(D.flat q).2 e] at mem
      exact mem
  have mono := (D.flat q).strictMonoOn_base (D.coupon_blackboard q) e
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  change (P.coreCurve _ _).1 ∈ Ioo _ _ ∧ (P.coreCurve _ _).2.2 = _
  rw [← eq]
  exact ⟨⟨(base 0 h0).1.1.trans_lt (mono h0 (Ioo_subset_Icc_self inside) inside.1),
    (mono (Ioo_subset_Icc_self inside) h1 inside.2).trans_le (base 1 h1).1.2⟩,
    (base u (Ioo_subset_Icc_self inside)).2.2⟩

include D in
theorem strictMono_couponCorePoint (q : Fin G.surface.coupons) (e : Base) :
    StrictMono fun i ↦ (G.surface.location (G.surface.couponCorePoint q e i)).1 := by
  intro i j hij
  let P := G.surface
  obtain ⟨u,hu,eu⟩ := P.couponCorePoint_mem_attachment q e i
  obtain ⟨v,hv,ev⟩ := P.couponCorePoint_mem_attachment q e j
  change (P.coreCurve _ _).1 < (P.coreCurve _ _).1
  rw [← eu,← ev]
  have mem {n y} (h : y ∈ Icc (P.interval q e n).left (P.interval q e n).right) : y ∈ Icc 0 1 :=
    ⟨(P.interval q e n).left_pos.le.trans h.1,h.2.trans (P.interval q e n).right_lt_one.le⟩
  exact (D.flat q).strictMonoOn_base (D.coupon_blackboard q) e (mem hu) (mem hv)
    ((hu.2.trans_lt (P.ordered q e i j hij)).trans_le hv.1)

theorem exists_couponCorePoint_of_mem_rectangle (q : Fin G.surface.coupons) (p : G.surface.CorePoint)
    (hit : G.surface.location p ∈ (D.frame q).rectangle) :
    ∃ e i, G.surface.couponCorePoint q e i = p := by
  have attached := (D.coupon_contacts p q).mp hit
  obtain ⟨b | j,u⟩ := p
  · obtain ⟨e,side,i,he,port⟩ := attached
    exact ⟨side,i,(congrArg G.surface.endCorePoint (G.surface.ends.symm_apply_eq.mpr port.symm)).trans
      (congrArg (Sigma.mk _) (Subtype.ext he.symm))⟩
  · exact attached.elim

end StandardProjection

end Turaev94.RibbonGraphs
