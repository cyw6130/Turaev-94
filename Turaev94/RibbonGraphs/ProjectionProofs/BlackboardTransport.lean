/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transporting oriented smooth patches by slab isotopies

At both boundary planes the derivative is determined by the derivative within the
slab. The space derivative of an ambient isotopy has positive Jacobian, so its
differential takes the entire positive transverse half-space to the new half-space.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

noncomputable section

/-- Determinant in the fixed right-handed ambient coordinates. -/
def Space.jacobian (A : Space →L[ℝ] Space) : ℝ :=
  orientedVolume (A (1,0,0)) (A (0,1,0)) (A (0,0,1))

theorem Space.orientedVolume_map (A : Space →L[ℝ] Space) (x y z : Space) :
    orientedVolume (A x) (A y) (A z) = jacobian A * orientedVolume x y z := by
  have decomp (v : Space) : A v = v.1 • A (1,0,0) + v.2.1 • A (0,1,0) + v.2.2 • A (0,0,1) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    exact congrArg A (by ext <;> simp)
  rw [decomp x,decomp y,decomp z]
  dsimp [jacobian,orientedVolume]
  ring

theorem uniqueDiffOn_slab : UniqueDiffOn ℝ slab := by
  have he : slab = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc 0 1) := by ext; simp [slab]
  rw [he]
  exact UniqueDiffOn.prod uniqueDiffOn_univ (UniqueDiffOn.prod uniqueDiffOn_univ uniqueDiffOn_Icc_zero_one)

namespace AmbientIsotopy

theorem contDiff_endpoint (I : AmbientIsotopy) : ContDiff ℝ ∞ I.endpoint :=
  I.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem endpoint_mapsTo (I : AmbientIsotopy) : MapsTo I.endpoint slab slab :=
  I.maps_slab 1 ⟨zero_le_one,le_rfl⟩

theorem leftInverse_fderiv_endpoint (I : AmbientIsotopy) {x : Space} (hx : x ∈ slab) :
    LeftInverse (fderiv ℝ I.symm.endpoint (I.endpoint x)) (fderiv ℝ I.endpoint x) :=
  fun v ↦ congrArg Prod.snd (I.leftInvOn_tangentEndpoint (x := (x,v)) hx)

theorem jacobian_endpoint_pos (I : AmbientIsotopy) {x : Space} (hx : x ∈ slab) :
    0 < Space.jacobian (fderiv ℝ I.endpoint x) := by
  let f (t : ℝ) (y : Space) := I.forward (t,y)
  let g (t : ℝ) (y : Space) := I.backward (t,y)
  let D t := fderiv ℝ (f t) x
  have sm (t) : ContDiff ℝ ∞ (f t) := I.smooth.comp (contDiff_const.prodMk contDiff_id)
  have sg (t) : ContDiff ℝ ∞ (g t) := I.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have hc : Continuous D :=
    (ContDiff.fderiv (f := f) (n := 0) I.smooth contDiff_const (by decide)).continuous
  have hv (v : Space) : Continuous (fun t ↦ D t v) := hc.clm_apply continuous_const
  have vol : Continuous (fun t ↦ Space.jacobian (D t)) := by
    unfold Space.jacobian orientedVolume
    fun_prop (disch := assumption)
  have eqDeriv {F : Space → Space} (df : DifferentiableAt ℝ F x) (he : EqOn F id slab) :
      fderiv ℝ F x = ContinuousLinearMap.id ℝ Space := by
    have d := fderivWithin_congr' (𝕜 := ℝ) he hx
    rwa [fderivWithin_eq_fderiv (uniqueDiffOn_slab x hx) df,
      fderivWithin_eq_fderiv (uniqueDiffOn_slab x hx) differentiableAt_id, fderiv_id] at d
  have start : Space.jacobian (D 0) = 1 := by
    rw [show D 0 = _ from eqDeriv ((sm 0).differentiable (by decide) x) I.start]
    norm_num [Space.jacobian,orientedVolume]
  have ne (t) (ht : t ∈ Icc (0 : ℝ) 1) : Space.jacobian (D t) ≠ 0 := by
    let B := fderiv ℝ (g t) (f t x)
    have si := (sg t).differentiable (by decide) (f t x)
    have sf := (sm t).differentiable (by decide) x
    have h := eqDeriv (si.comp x sf) (show EqOn (g t ∘ f t) id slab from I.left_inv t ht)
    rw [fderiv_comp x si sf] at h
    have inv (v : Space) : B (D t v) = v := DFunLike.congr_fun h v
    have prod := Space.orientedVolume_map B (D t (1,0,0)) (D t (0,1,0)) (D t (0,0,1))
    rw [inv,inv,inv] at prod
    change _ = _ * Space.jacobian (D t) at prod
    intro zero
    norm_num [zero,orientedVolume] at prod
  by_contra! h
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (zero_le_one' ℝ) vol.continuousOn
    (show 0 ∈ Icc (Space.jacobian (D 1)) (Space.jacobian (D 0)) from ⟨h,by rw [start]; norm_num⟩)
  exact ne t ht eq

end AmbientIsotopy

namespace SmoothPatch

/-- The same parameter square moved by an ambient isotopy. -/
def moved (P : SmoothPatch) (I : AmbientIsotopy) (hs : P.support ⊆ slab) : SmoothPatch where
  param := I.endpoint ∘ P.param
  smooth := I.contDiff_endpoint.comp P.smooth
  immersion x hx := by
    rw [fderiv_comp x (I.differentiable_endpoint _) (P.smooth.differentiable (by decide) _)]
    exact (I.leftInverse_fderiv_endpoint (hs (mem_image_of_mem P.param hx))).injective.comp (P.immersion _ hx)

theorem moved_support (P : SmoothPatch) (I : AmbientIsotopy) (hs : P.support ⊆ slab) :
    (P.moved I hs).support = I.endpoint '' P.support := (image_image I.endpoint P.param unitSquare).symm

theorem moved_base (P : SmoothPatch) (I : AmbientIsotopy) (hs : P.support ⊆ slab) (e : Base) :
    (P.moved I hs).base e = I.endpoint '' P.base e :=
  (image_image I.endpoint (fun x ↦ P.param (x,e.coordinate)) (Icc 0 1)).symm

theorem moved_volume (P : SmoothPatch) (I : AmbientIsotopy) (p : ℝ × ℝ) (v : Space) :
    orientedVolume (fderiv ℝ (I.endpoint ∘ P.param) p (1,0))
      (fderiv ℝ (I.endpoint ∘ P.param) p (0,1)) (fderiv ℝ I.endpoint (P.param p) v) =
    Space.jacobian (fderiv ℝ I.endpoint (P.param p)) *
      orientedVolume (fderiv ℝ P.param p (1,0)) (fderiv ℝ P.param p (0,1)) v := by
  rw [fderiv_comp p (I.differentiable_endpoint _) (P.smooth.differentiable (by decide) _)]
  exact Space.orientedVolume_map ..

theorem moved_orientedSupport (P : SmoothPatch) (I : AmbientIsotopy) (hs : P.support ⊆ slab) :
    I.tangentEndpoint '' P.orientedSupport = (P.moved I hs).orientedSupport := by
  ext ⟨x,v⟩
  constructor
  · rintro ⟨⟨y,w⟩,⟨p,hp,rfl,pos⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨p,hp,rfl,(P.moved_volume I p w).symm ▸ mul_pos
      (I.jacobian_endpoint_pos (hs (mem_image_of_mem P.param hp))) pos⟩
  · rintro ⟨p,hp,he,pos⟩
    change I.endpoint (P.param p) = x at he
    subst x
    let u := P.param p
    let w := fderiv ℝ I.symm.endpoint (I.endpoint u) v
    have hu : u ∈ slab := hs (mem_image_of_mem _ hp)
    have inv := I.symm.leftInverse_fderiv_endpoint (I.endpoint_mapsTo hu) v
    have hw : fderiv ℝ I.endpoint u w = v := by
      change fderiv ℝ I.endpoint (I.symm.endpoint (I.endpoint u)) w = v at inv
      rwa [I.leftInvOn_endpoint hu] at inv
    refine ⟨(u,w),⟨p,hp,rfl,?_⟩,Prod.ext rfl hw⟩
    change 0 < orientedVolume (fderiv ℝ (I.endpoint ∘ P.param) p _) (fderiv ℝ (I.endpoint ∘ P.param) p _) v at pos
    rw [← hw,P.moved_volume] at pos
    exact pos_of_mul_pos_right pos (I.jacobian_endpoint_pos hu).le

end SmoothPatch

end

end Turaev94.RibbonGraphs
