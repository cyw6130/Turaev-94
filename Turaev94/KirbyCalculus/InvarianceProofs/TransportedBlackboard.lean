/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.FramedUnion
import Turaev94.KirbyCalculus.InvarianceProofs.AnnularOrientation
import Turaev94.KirbyCalculus.InvarianceProofs.AnnularSurface

/-!
# Blackboard orientation of a transported annular chart

Two smooth extensions agreeing on the entire parameter square have the same
two chart derivatives, even at the boundary. The terminal map of the slab
isotopy has positive determinant. Its transport of the oriented support
therefore determines the blackboard sign in the transported chart.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Function
open scoped ContDiff

/-- Determinant in the fixed right-handed ambient coordinates. -/
private def jacobian (A : Space →L[ℝ] Space) : ℝ :=
  orientedVolume (A (1,0,0)) (A (0,1,0)) (A (0,0,1))

private theorem volume_map (A : Space →L[ℝ] Space) (x y z : Space) :
    orientedVolume (A x) (A y) (A z) = jacobian A * orientedVolume x y z := by
  have decomp (v : Space) : A v = v.1 • A (1,0,0) + v.2.1 • A (0,1,0) + v.2.2 • A (0,0,1) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    exact congrArg A (by ext <;> simp)
  rw [decomp x,decomp y,decomp z]
  dsimp [jacobian,orientedVolume]
  ring

private theorem uniqueDiffOn_slab : UniqueDiffOn ℝ slab := by
  have he : slab = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc 0 1) := by ext; simp [slab]
  rw [he]
  exact UniqueDiffOn.prod uniqueDiffOn_univ (UniqueDiffOn.prod uniqueDiffOn_univ uniqueDiffOn_Icc_zero_one)

private theorem contDiff_endpoint (I : AmbientIsotopy) : ContDiff ℝ ∞ I.endpoint :=
  I.smooth.comp (contDiff_const.prodMk contDiff_id)

private theorem endpoint_mapsTo (I : AmbientIsotopy) : MapsTo I.endpoint slab slab :=
  I.maps_slab 1 ⟨zero_le_one,le_rfl⟩

private theorem leftInverse_fderiv_endpoint (I : AmbientIsotopy) {x : Space} (hx : x ∈ slab) :
    LeftInverse (fderiv ℝ I.symm.endpoint (I.endpoint x)) (fderiv ℝ I.endpoint x) :=
  fun v ↦ congrArg Prod.snd (I.leftInvOn_tangentEndpoint (x := (x,v)) hx)

private theorem jacobian_endpoint_pos (I : AmbientIsotopy) {x : Space} (hx : x ∈ slab) :
    0 < jacobian (fderiv ℝ I.endpoint x) := by
  let f (t : ℝ) (y : Space) := I.forward (t,y)
  let g (t : ℝ) (y : Space) := I.backward (t,y)
  let D t := fderiv ℝ (f t) x
  have sm (t) : ContDiff ℝ ∞ (f t) := I.smooth.comp (contDiff_const.prodMk contDiff_id)
  have sg (t) : ContDiff ℝ ∞ (g t) := I.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have hc : Continuous D :=
    (ContDiff.fderiv (f := f) (n := 0) I.smooth contDiff_const (by decide)).continuous
  have hv (v : Space) : Continuous (fun t ↦ D t v) := hc.clm_apply continuous_const
  have vol : Continuous (fun t ↦ jacobian (D t)) := by
    unfold jacobian orientedVolume
    fun_prop (disch := assumption)
  have eqDeriv {F : Space → Space} (df : DifferentiableAt ℝ F x) (he : EqOn F id slab) :
      fderiv ℝ F x = ContinuousLinearMap.id ℝ Space := by
    have d := fderivWithin_congr' (𝕜 := ℝ) he hx
    rwa [fderivWithin_eq_fderiv (uniqueDiffOn_slab x hx) df,
      fderivWithin_eq_fderiv (uniqueDiffOn_slab x hx) differentiableAt_id, fderiv_id] at d
  have start : jacobian (D 0) = 1 := by
    rw [show D 0 = _ from eqDeriv ((sm 0).differentiable (by decide) x) I.start]
    norm_num [jacobian,orientedVolume]
  have ne (t) (ht : t ∈ Icc (0 : ℝ) 1) : jacobian (D t) ≠ 0 := by
    let B := fderiv ℝ (g t) (f t x)
    have si := (sg t).differentiable (by decide) (f t x)
    have sf := (sm t).differentiable (by decide) x
    have h := eqDeriv (si.comp x sf) (show EqOn (g t ∘ f t) id slab from I.left_inv t ht)
    rw [fderiv_comp x si sf] at h
    have inv (v : Space) : B (D t v) = v := DFunLike.congr_fun h v
    have prod := volume_map B (D t (1,0,0)) (D t (0,1,0)) (D t (0,0,1))
    rw [inv,inv,inv] at prod
    change _ = _ * jacobian (D t) at prod
    intro zero
    norm_num [zero,orientedVolume] at prod
  by_contra! h
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (zero_le_one' ℝ) vol.continuousOn
    (show 0 ∈ Icc (jacobian (D 1)) (jacobian (D 0)) from ⟨h,by rw [start]; norm_num⟩)
  exact ne t ht eq

/-- An agreement on the closed parameter square transports the full oriented
support when the maps on the source slab are ambient-isotopic to the identity. -/
theorem orientedSupport_eq_of_transported_patch {A Q : SmoothPatch} (I : AmbientIsotopy)
    (hs : A.support ⊆ slab) (chart : EqOn Q.param (I.endpoint ∘ A.param) unitSquare) :
    I.tangentEndpoint '' A.orientedSupport = Q.orientedSupport := by
  have diff (p) (hp : p ∈ unitSquare) : fderiv ℝ Q.param p =
      (fderiv ℝ I.endpoint (A.param p)).comp (fderiv ℝ A.param p) := by
    have hh := fderivWithin_congr' (𝕜 := ℝ) chart hp
    have un : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
    rwa [fderivWithin_eq_fderiv (un p hp) (Q.smooth.differentiable (by simp) p),
      fderivWithin_eq_fderiv (un p hp) ((I.differentiable_endpoint _).comp _ (A.smooth.differentiable (by simp) p)),
      fderiv_comp _ (I.differentiable_endpoint _) (A.smooth.differentiable (by simp) _)] at hh
  ext ⟨x,v⟩
  constructor
  · rintro ⟨⟨_,w⟩,⟨p,hp,rfl,positive⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine ⟨p,hp,chart hp,?_⟩
    rw [diff p hp]
    exact (volume_map ..).symm ▸ mul_pos (jacobian_endpoint_pos I (hs ⟨p,hp,rfl⟩)) positive
  · rintro ⟨p,hp,rfl,positive⟩
    let y := A.param p
    have hy : y ∈ slab := hs ⟨p,hp,rfl⟩
    let w := fderiv ℝ I.symm.endpoint (I.endpoint y) v
    have inv := leftInverse_fderiv_endpoint I.symm (endpoint_mapsTo I hy) v
    have hw : fderiv ℝ I.endpoint y w = v := by
      change fderiv ℝ I.endpoint (I.symm.endpoint (I.endpoint y)) w = v at inv
      rwa [I.leftInvOn_endpoint hy] at inv
    refine ⟨(y,w),⟨p,hp,rfl,?_⟩,Prod.ext (chart hp).symm hw⟩
    rw [diff p hp,← hw] at positive
    exact pos_of_mul_pos_right (volume_map .. ▸ positive) (jacobian_endpoint_pos I hy).le

/-- Transport with the given annulus chart preserves its full oriented support. -/
theorem orientedSupport_eq_of_transported_chart {A Q : Annulus} (I : AmbientIsotopy)
    (hs : A.support ⊆ slab) (chart : EqOn Q.param (I.endpoint ∘ A.param) unitSquare) :
    I.tangentEndpoint '' A.orientedSupport = Q.orientedSupport :=
  orientedSupport_eq_of_transported_patch I hs chart

/-- Blackboard positivity is shared by two angular charts with the same oriented support. -/
theorem isBlackboard_of_orientedSupport_eq {A B : Annulus} (eq : A.orientedSupport = B.orientedSupport)
    (bb : B.IsBlackboard) : A.IsBlackboard := by
  intro u hu
  obtain ⟨N,_,pos⟩ := A.exists_positive_normal
  have point : (A.param u,N (A.param u)) ∈ B.orientedSupport := eq ▸ ⟨u,hu,rfl,pos u hu⟩
  obtain ⟨v,hv,he,_⟩ := point
  have vol (x y : Space) : orientedVolume x y (0,-1,0) = pictureArea (picture x) (picture y) := by
    simp [orientedVolume,pictureArea,picture,sub_eq_add_neg]
  have hn : (A.param u,((0,-1,0) : Space)) ∈ B.orientedSupport :=
    ⟨v,hv,he,(vol ..).symm ▸ bb v hv⟩
  obtain ⟨w,hw,hw',positive⟩ := eq.symm ▸ hn
  change 0 < orientedVolume _ _ (0,-1,0) at positive
  rw [A.fderiv_eq_of_param_eq hw hu hw',vol] at positive
  exact positive

end Turaev94.KirbyCalculus
