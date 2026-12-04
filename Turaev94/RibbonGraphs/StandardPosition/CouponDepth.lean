/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsProjection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Depth separation near a flat coupon

A defining function for the smooth surface has nonzero depth differential on a
flat coupon, including its edges and corners. The picture coordinates together
with this function give a local coordinate system. Compactness then separates
the entire coupon from other sheets projecting to its closed rectangle.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

namespace CouponFrame

variable {k l : ℕ} {G : RibbonSurface k l} {q : Fin G.coupons} {F : CouponFrame}

private abbrev liftPoint (y : ℝ) (u : ℝ × ℝ) : Space := (u.1, y, u.2)

private theorem depth_deriv_ne {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    {u : ℝ × ℝ} (hu : u ∈ F.rectangle) (A : fderiv ℝ g (liftPoint F.depth u) ≠ 0)
    (zero : (fun v ↦ g (liftPoint F.depth v)) =ᶠ[𝓝[F.rectangle] u] fun _ ↦ 0) :
    fderiv ℝ g (liftPoint F.depth u) (0,1,0) ≠ 0 := by
  let L := fderiv ℝ g (liftPoint F.depth u)
  have ud : UniqueDiffWithinAt ℝ F.rectangle u :=
    ((uniqueDiffOn_Icc F.width_pos).prod (uniqueDiffOn_Icc F.height_pos)) u hu
  have dp : HasFDerivAt (liftPoint F.depth)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) u :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const F.depth u).prodMk hasFDerivAt_snd)
  have dg := (hg.differentiable (by decide) _).hasFDerivAt.comp u dp
  have eq := zero.fderivWithin_eq_of_mem (𝕜 := ℝ) hu
  change fderivWithin ℝ (g ∘ liftPoint F.depth) F.rectangle u = _ at eq
  rw [dg.hasFDerivWithinAt.fderivWithin ud, (hasFDerivWithinAt_const _ _ _).fderivWithin ud] at eq
  have plane (v : ℝ × ℝ) : L (v.1,0,v.2) = 0 := DFunLike.congr_fun eq v
  intro h
  apply A
  apply ContinuousLinearMap.ext
  intro v
  change L v = 0
  have decomp : v = (v.1,0,v.2.2) + v.2.1 • (0,1,0) := by ext <;> simp
  conv_lhs => rw [decomp, map_add, map_smul, plane (v.1,v.2.2), show L (0,1,0) = 0 from h]
  simp

private theorem exists_injOn_seam_coordinates {g : Space → ℝ} {p : Space}
    (hg : ContDiff ℝ ∞ g) (depth : fderiv ℝ g p (0,1,0) ≠ 0) :
    ∃ V ∈ 𝓝 p, InjOn (fun x : Space ↦ (x.1,g x,x.2.2)) V := by
  let f (x : Space) : Space := (x.1,g x,x.2.2)
  have df := hasFDerivAt_fst.prodMk (((hg.differentiable (by decide) p).hasFDerivAt).prodMk
    (hasFDerivAt_snd.comp p hasFDerivAt_snd))
  let L := fderiv ℝ f p
  have applyL (v : Space) : L v = (v.1, fderiv ℝ g p v, v.2.2) :=
    DFunLike.congr_fun (show HasFDerivAt f _ p from df).fderiv v
  have ker : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have eq := (applyL v).symm.trans hv
    obtain ⟨hx,hg',hz⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    have decomp : v = v.2.1 • (0,1,0) := by ext <;> simp [hx,hz]
    have hy : v.2.1 = 0 := (mul_eq_zero.mp (by
      simpa only [map_smul, smul_eq_mul] using (congrArg (fderiv ℝ g p) decomp).symm.trans hg')).resolve_right depth
    exact Prod.ext hx (Prod.ext hy hz)
  let E := ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
  have smooth : ContDiff ℝ ∞ f := contDiff_fst.prodMk (hg.prodMk contDiff_snd.snd)
  have d : HasStrictFDerivAt f (E : Space →L[ℝ] Space) p := smooth.hasStrictFDerivAt (by decide)
  exact ⟨_,(d.toOpenPartialHomeomorph f).open_source.mem_nhds d.mem_toOpenPartialHomeomorph_source,
    (d.toOpenPartialHomeomorph f).injOn⟩

/-- In a uniform depth interval around a flat coupon, its rectangle meets
the surface only at the depth of the coupon. -/
theorem eventually_eq_depth_on_rectangle (flat : F.Realizes (G.coupon q)) :
    ∀ᶠ y in 𝓝 F.depth, ∀ u ∈ F.rectangle, (u.1,y,u.2) ∈ G.support → y = F.depth := by
  have onCoupon {u : ℝ × ℝ} (h : u ∈ F.rectangle) : liftPoint F.depth u ∈ G.support :=
    Or.inr (mem_iUnion.mpr ⟨q,flat.1 ▸ ⟨h,rfl⟩⟩)
  suffices h : ∀ᶠ y in 𝓝 F.depth, ∀ u ∈ F.rectangle,
      u ∈ F.rectangle → liftPoint y u ∈ G.support → y = F.depth from
    h.mono fun _ hy u hu ↦ hy u hu hu
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact F.rectangle).eventually_forall_of_forall_eventually
  intro u hu
  let p := liftPoint F.depth u
  obtain ⟨U,g,op,mem,hg,dg,level⟩ := G.smooth_seams p (onCoupon hu)
  have liftCont (y : ℝ) : Continuous (liftPoint y) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have near : ∀ᶠ v in 𝓝 u, liftPoint F.depth v ∈ U :=
    (liftCont _).continuousAt.preimage_mem_nhds (op.mem_nhds mem)
  have zero : (fun v ↦ g (liftPoint F.depth v)) =ᶠ[𝓝[F.rectangle] u] fun _ ↦ 0 := by
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv hr
    exact level _ ⟨hv,onCoupon hr⟩
  obtain ⟨V,hV,inj⟩ := exists_injOn_seam_coordinates hg (depth_deriv_ne hg hu dg zero)
  have both : U ∩ V ∈ 𝓝 p := inter_mem (op.mem_nhds mem) hV
  have moving : Continuous (fun w : ℝ × (ℝ × ℝ) ↦ liftPoint w.1 w.2) :=
    continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)
  have frozen := (liftCont F.depth).comp (continuous_snd (X := ℝ))
  filter_upwards [moving.continuousAt.preimage_mem_nhds both,
    frozen.continuousAt.preimage_mem_nhds both] with w hw hw' hr hs
  have eq := inj hw.2 hw'.2 (Prod.ext rfl (Prod.ext
    ((level _ ⟨hw.1,hs⟩).trans (level _ ⟨hw'.1,onCoupon hr⟩).symm) rfl))
  exact congrArg (fun x : Space ↦ x.2.1) eq

end CouponFrame

end Turaev94.RibbonGraphs
