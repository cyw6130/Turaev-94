/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.FrameMotion
import Turaev94.RibbonGraphs.RealizationProofs.OrientedTransport
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Matching the embedded images of flat coupons

A flat blackboard coupon has the same transverse half-space at every point,
including the edges and corners. A frame motion therefore matches its
oriented support and its two distinguished bases for arbitrary smooth
parametrizations of the rectangles.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

/-- Transverse vectors of a flat blackboard patch point toward negative depth. -/
theorem SmoothPatch.IsBlackboard.mem_orientedSupport_iff_of_depth {P : SmoothPatch}
    (h : P.IsBlackboard) {d : ℝ} (flat : ∀ p ∈ P.support, p.2.1 = d) (x v : Space) :
    (x,v) ∈ P.orientedSupport ↔ x ∈ P.support ∧ v.2.1 < 0 := by
  have zero {q} (hq : q ∈ unitSquare) (w : ℝ × ℝ) : (fderiv ℝ P.param q w).2.1 = 0 := by
    let y := transverseCoord
    have hd := y.hasFDerivAt.comp q ((P.smooth.differentiable (by decide)) q).hasFDerivAt
    have eq : EqOn (y ∘ P.param) (fun _ ↦ d) unitSquare := fun p hp ↦ flat _ ⟨p,hp,rfl⟩
    have hu : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
    have he := fderivWithin_congr' (𝕜 := ℝ) eq hq
    rw [fderivWithin_eq_fderiv (hu _ hq) hd.differentiableAt, hd.fderiv,
      (hasFDerivWithinAt_const (c := d) q unitSquare).fderivWithin (hu _ hq)] at he
    exact DFunLike.congr_fun he w
  have positive {q} (hq : q ∈ unitSquare) :
      0 < orientedVolume (fderiv ℝ P.param q (1,0)) (fderiv ℝ P.param q (0,1)) v ↔ v.2.1 < 0 := by
    rw [show orientedVolume (fderiv ℝ P.param q (1,0)) (fderiv ℝ P.param q (0,1)) v =
      pictureArea (picture (fderiv ℝ P.param q (1,0))) (picture (fderiv ℝ P.param q (0,1))) *
        (-v.2.1) by unfold orientedVolume pictureArea picture; rw [zero hq, zero hq]; ring]
    exact (mul_pos_iff_of_pos_left (h q hq)).trans neg_pos
  constructor
  · rintro ⟨q,hq,rfl,hv⟩
    exact ⟨⟨q,hq,rfl⟩, (positive hq).mp hv⟩
  · rintro ⟨⟨q,hq,rfl⟩,hv⟩
    exact ⟨q,hq,rfl,(positive hq).mpr hv⟩

namespace CouponFrame

/-- Match two flat coupons in the interior, including orientation and both bases. -/
theorem exists_isotopy_matching {F H : CouponFrame} {P Q : Coupon}
    (hF : 0 < F.bottom ∧ F.top < 1) (hH : 0 < H.bottom ∧ H.top < 1)
    (flatP : F.Realizes P) (flatQ : H.Realizes Q) (bp : P.IsBlackboard) (bq : Q.IsBlackboard) :
    ∃ I : AmbientIsotopy, I.tangentEndpoint '' P.orientedSupport = Q.orientedSupport ∧
      ∀ b, I.endpoint '' P.base b = Q.base b := by
  obtain ⟨I, f, k, cf, mf, bottom, top, hk, width, formula⟩ := F.exists_isotopy_to_frame H hF hH
  let X (x : ℝ) := H.left+k*(x-F.left)
  have left : X F.left = H.left := by simp [X]
  have right : X F.right = H.right := by dsimp [X]; rw [width]; ring
  have mx : StrictMono X := fun a b hab ↦ add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hab _) hk) _
  have xmem {x : ℝ} : X x ∈ Icc H.left H.right ↔ x ∈ Icc F.left F.right := by
    rw [← left, ← right]
    exact and_congr mx.le_iff_le mx.le_iff_le
  have hitX {x : ℝ} (hx : x ∈ Icc H.left H.right) : ∃ u ∈ Icc F.left F.right, X u = x := by
    apply intermediate_value_Icc F.width_pos.le
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
    change x ∈ Icc (X F.left) (X F.right)
    rwa [left, right]
  have zmem {z : ℝ} : f z ∈ Icc H.bottom H.top ↔ z ∈ Icc F.bottom F.top := by
    rw [← bottom, ← top]
    exact and_congr mf.le_iff_le mf.le_iff_le
  have hitZ {z : ℝ} (hz : z ∈ Icc H.bottom H.top) : ∃ w ∈ Icc F.bottom F.top, f w = z := by
    apply intermediate_value_Icc F.height_pos.le cf.continuousOn
    rwa [bottom, top]
  have boundsP {p : Space} (hp : p ∈ P.support) :=
    (show picture p ∈ F.rectangle ∧ p.2.1 = F.depth from flatP.1.subset hp)
  have boundsQ {p : Space} (hp : p ∈ Q.support) :=
    (show picture p ∈ H.rectangle ∧ p.2.1 = H.depth from flatQ.1.subset hp)
  have onto : I.endpoint '' P.support = Q.support := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨⟨hx,hz⟩,hy⟩ := boundsP hu
      rw [flatQ.1,(formula u hz).1]
      exact ⟨⟨xmem.mpr hx, zmem.mpr hz⟩, by dsimp only; rw [hy]; ring⟩
    · intro hp
      obtain ⟨⟨hx,hz⟩,hy⟩ := boundsQ hp
      obtain ⟨u,hu,eu⟩ := hitX hx
      obtain ⟨w,hw,ew⟩ := hitZ hz
      refine ⟨(u,F.depth,w),flatP.1.symm ▸ ⟨⟨hu,hw⟩,rfl⟩,?_⟩
      rw [(formula _ hw).1]
      exact Prod.ext eu (Prod.ext (by dsimp only; rw [hy]; ring) ew)
  refine ⟨I, ?_, fun b ↦ ?_⟩
  · ext ⟨p,v⟩
    have pflat := bp.mem_orientedSupport_iff_of_depth (fun x hx ↦ (boundsP hx).2)
    have qflat := bq.mem_orientedSupport_iff_of_depth (fun x hx ↦ (boundsQ hx).2)
    rw [qflat]
    constructor
    · rintro ⟨⟨u,w⟩, hw, eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (I.endpoint u, fderiv ℝ I.endpoint u w) = (p,v) from eq)
      obtain ⟨hu,neg⟩ := (pflat u w).mp hw
      exact ⟨onto ▸ mem_image_of_mem I.endpoint hu, lt_of_eq_of_lt ((formula u (boundsP hu).1.2).2 w) neg⟩
    · rintro ⟨hp,neg⟩
      obtain ⟨u,hu,rfl⟩ := onto.symm ▸ hp
      have slabU : u ∈ slab := ⟨hF.1.le.trans (boundsP hu).1.2.1, (boundsP hu).1.2.2.trans hF.2.le⟩
      obtain ⟨w,ew⟩ := I.fderiv_endpoint_surjective slabU v
      refine ⟨(u,w), (pflat u w).mpr ⟨hu,?_⟩, Prod.ext rfl ew⟩
      rw [← (formula u (boundsP hu).1.2).2 w, ew]
      exact neg
  · have hb : F.baseHeight b ∈ Icc F.bottom F.top := by
      cases b
      · exact left_mem_Icc.mpr F.height_pos.le
      · exact right_mem_Icc.mpr F.height_pos.le
    have hm : f (F.baseHeight b) = H.baseHeight b := by cases b <;> assumption
    ext p
    rw [flatP.2 b, flatQ.2 b]
    constructor
    · rintro ⟨u,⟨hx,hy,hz⟩,rfl⟩
      rw [(formula u (hz.symm ▸ hb)).1]
      exact ⟨xmem.mpr hx, by dsimp only; rw [hy]; ring, hz ▸ hm⟩
    · rintro ⟨hx,hy,hz⟩
      obtain ⟨u,hu,eu⟩ := hitX hx
      refine ⟨(u,F.depth,F.baseHeight b),⟨hu,rfl,rfl⟩,?_⟩
      rw [(formula _ hb).1]
      exact Prod.ext eu (Prod.ext (by dsimp only; rw [hy]; ring) (hm.trans hz.symm))

end CouponFrame

end Turaev94.RibbonGraphs
