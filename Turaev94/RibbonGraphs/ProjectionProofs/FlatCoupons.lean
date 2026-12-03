/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsAxes
public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsStraighten

/-!
# Ambient flattening of marked coupons

The endpoint formula is affine on the whole marked parameter square. The positive
width and height place the distinguished base below the upper base and send both
base parametrizations in order of increasing abscissa.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

private theorem invertible_of_injective (L : Space →L[ℝ] Space) (h : Injective L) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h) (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp h)),rfl⟩

private theorem chart_deriv_injective (e : OpenPartialHomeomorph Space Space)
    (he : ContDiff ℝ ∞ e) (hinv : ContDiffOn ℝ ∞ e.symm e.target) {p : Space} (hp : p ∈ e.source) :
    Injective (fderiv ℝ e p) := by
  have d := ((hinv _ (e.map_source hp)).contDiffAt (e.open_target.mem_nhds
    (e.map_source hp))).differentiableAt (by decide)
  have eq : e.symm ∘ e =ᶠ[𝓝 p] id := mem_of_superset (e.open_source.mem_nhds hp)
    (fun _ hx ↦ e.left_inv hx)
  have comp := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p d (he.differentiable (by decide) _),fderiv_id] at comp
  exact fun x y h ↦ (DFunLike.congr_fun comp x).symm.trans
    ((congrArg (fderiv ℝ e.symm (e p)) h).trans (DFunLike.congr_fun comp y))

/-- Straighten an entire coupon in a given ambient chart. Throughout the motion, the
isotopy is stationary on the complement of the chart in the slab. -/
theorem Coupon.exists_flattening_isotopy (P : Coupon) (e : OpenPartialHomeomorph Space Space)
    (hin : ({0} ×ˢ unitSquare) ⊆ e.source) (he : ContDiff ℝ ∞ e)
    (hinv : ContDiffOn ℝ ∞ e.symm e.target) (hs : ∀ x ∈ e.target, x.2.2 ∈ Ioo (0 : ℝ) 1)
    (param : ∀ p, e (0,p) = P.param p) (v : Space)
    (path : ∀ t ∈ Icc (0 : ℝ) 1, P.param (1/2,1/2) + t • v ∈ e.target)
    {W : Set Space} (hW : W ∈ 𝓝 (P.param (1/2,1/2) + v)) :
    let c := P.param (1/2,1/2) + v
    ∃ (I : AmbientIsotopy) (w h : ℝ), 0 < w ∧ 0 < h ∧
      (∀ p ∈ unitSquare, I.endpoint (P.param p) =
        (c.1+w*(p.1-1/2),c.2.1,c.2.2+h*(p.2-1/2))) ∧
      I.endpoint '' P.support ⊆ W ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab, x ∉ e.target → I.forward (t,x) = x := by
  let mid : ℝ × ℝ := (1/2,1/2)
  let p₀ : Space := (0,mid)
  let c := e p₀
  let D := fderiv ℝ e p₀
  let B := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hm : mid ∈ unitSquare := by norm_num [mid,unitSquare]
  have hp := hin (show p₀ ∈ ({0} : Set ℝ) ×ˢ unitSquare from ⟨rfl,hm⟩)
  have injD := chart_deriv_injective e he hinv hp
  obtain ⟨A,w,h,hw,hh,sm,start,inj,rect⟩ := Coupon.exists_rectifying_linear_path (D.comp B)
    (injD.comp (fun _ _ eq ↦ congrArg Prod.snd eq))
  have pc : c = P.param mid := param mid
  let f (t : ℝ) (x : Space) := (c + t • v) + A t ((e x-c) + t • (D (x-p₀) - (e x-c)))
  have smf : ContDiff ℝ ∞ (uncurry f) := (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (sm.comp (contDiff_fst.prodMk
    (((he.comp contDiff_snd).sub contDiff_const).add (contDiff_fst.smul
      ((D.contDiff.comp (contDiff_snd.sub contDiff_const)).sub ((he.comp contDiff_snd).sub contDiff_const))))))
  have ctr (t) : f t p₀ = c + t • v := by simp [f,c]

  have de := (he.differentiable (by decide) p₀).hasFDerivAt.sub_const c
  have dl : HasFDerivAt (fun x ↦ D (x-p₀)) D p₀ := D.hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀).sub_const p₀)
  have df (t) : HasFDerivAt (f t) ((A t).comp D) p₀ := by
    have dz : HasFDerivAt (fun x ↦ D (x-p₀) - (e x-c)) (0 : Space →L[ℝ] Space) p₀ := by
      simpa only [D,sub_self,Pi.sub_def] using dl.sub de
    have dsum : HasFDerivAt (fun x ↦ (e x-c) + t • (D (x-p₀) - (e x-c))) D p₀ := by
      simpa only [smul_zero,add_zero,Pi.add_def,Pi.smul_def] using de.add (dz.const_smul t)
    exact (((A t).hasFDerivAt.comp p₀ dsum).const_add (c+t • v))
  obtain ⟨J,hJ,hout⟩ := AmbientIsotopy.exists_eq_germ_of_chart_path smf e.open_target hs
    (fun t ht ↦ by rw [ctr,pc]; exact path t ht) (fun t _ ↦ by
      rw [(df t).fderiv]
      exact invertible_of_injective _ ((inj t).comp injD))
  have germ : ∀ᶠ x in 𝓝 p₀, J.endpoint (e x) = (c+v) + A 1 (D (x-p₀)) := by
    filter_upwards [hJ] with x hx
    simpa [f,start,add_comm c, add_sub_cancel_left] using hx
  let V := {x : Space | J.endpoint x = (c+v) + A 1 (D (e.symm x-p₀))}
  have invc : ContinuousAt e.symm c :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hp))
  have near : V ∈ 𝓝 c := by
    have le : Tendsto e.symm (𝓝 c) (𝓝 p₀) := (e.left_inv hp) ▸ invc
    filter_upwards [le.eventually germ,e.open_target.mem_nhds (e.map_source hp)] with x hx ht
    rwa [e.right_inv ht] at hx
  have Jc : J.endpoint c = c+v := by simpa only [sub_self,map_zero,add_zero] using germ.self_of_nhds
  have keep : J.endpoint ⁻¹' W ∈ 𝓝 c := J.differentiable_endpoint.continuous.continuousAt.preimage_mem_nhds
    (show W ∈ 𝓝 (J.endpoint c) by rw [Jc,pc]; exact hW)
  obtain ⟨K,r,hr,hK,hV,houtK⟩ := P.exists_ambientIsotopy_shrink e hin he hinv hs param
    (show V ∩ J.endpoint ⁻¹' W ∈ 𝓝 (P.param (1/2,1/2)) from pc ▸ inter_mem near keep)
  refine ⟨K.trans J,w*r,h*r,mul_pos hw hr.1,mul_pos hh hr.1,fun p hp' ↦ ?_,?_,fun t ht x hx hu ↦ ?_⟩
  · let q := mid + r • (p-mid)
    have hq : q ∈ unitSquare := by
      have eq : q = (1-r) • mid + r • p := by simp only [q,sub_smul,one_smul,smul_sub]; abel
      rw [eq]
      exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) hm hp'
        (sub_nonneg.mpr hr.2) hr.1.le (sub_add_cancel _ _)
    have k : K.endpoint (P.param p) = e (0,q) := (hK p hp').trans (param q).symm
    have hmem := (hV (mem_image_of_mem _ (mem_image_of_mem P.param hp'))).1
    change J.endpoint (K.endpoint (P.param p)) = (c+v) + A 1 (D (e.symm (K.endpoint (P.param p))-p₀)) at hmem
    change J.endpoint (K.endpoint (P.param p)) = _
    rw [hmem,k,e.left_inv (hin (show (0,q) ∈ ({0} : Set ℝ) ×ˢ unitSquare from ⟨rfl,hq⟩))]
    have a : (0,q) - p₀ = B (q-mid) := Prod.ext (sub_self _) rfl
    rw [a,show A 1 (D (B (q-mid))) = _ from rect (q-mid),pc]
    ext <;> simp [q,mid] <;> ring
  · rintro _ ⟨x,hx,rfl⟩
    exact (hV (mem_image_of_mem _ hx)).2
  · change J.forward (t,K.forward (t,x)) = x
    rw [houtK t x hu,hout t ht x hx hu]

end Turaev94.RibbonGraphs
