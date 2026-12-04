/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.SnakeMotion
public import Turaev94.RibbonGraphs.Projection

/-!
# The projected snake ribbon

Each shear preserves signed area in the picture plane throughout the
ribbon. The projected core is embedded. Its only horizontal tangencies
are the two nondegenerate critical points of its height profile.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Snake

open Set CategoryTheory StandardProjection
open scoped ContDiff

noncomputable section

private theorem area_across {h : ℝ → ℝ} (hh : Differentiable ℝ h) (t : ℝ) (p a b : Space) :
    pictureArea (picture (fderiv ℝ (across h t) p a)) (picture (fderiv ℝ (across h t) p b)) =
      pictureArea (picture a) (picture b) := by
  let X := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let YZ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp YZ
  have H := ((hh p.2.2).hasDerivAt.comp_hasFDerivAt p Z.hasFDerivAt).const_mul t
  have F := (X.hasFDerivAt.add H).prodMk YZ.hasFDerivAt
  change HasFDerivAt (across h t) _ p at F
  rw [F.fderiv]
  dsimp [pictureArea,picture,X,YZ,Z]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul]
  ring

private theorem area_lift {v : ℝ → ℝ} (hv : Differentiable ℝ v) (t : ℝ) (p a b : Space) :
    pictureArea (picture (fderiv ℝ (lift v t) p a)) (picture (fderiv ℝ (lift v t) p b)) =
      pictureArea (picture a) (picture b) := by
  let X := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let YZ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let Y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp YZ
  let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp YZ
  have H := ((hv p.1).hasDerivAt.comp_hasFDerivAt p X.hasFDerivAt).const_mul t
  have F := X.hasFDerivAt.prodMk (Y.hasFDerivAt.prodMk (Z.hasFDerivAt.add H))
  change HasFDerivAt (lift v t) _ p at F
  rw [F.fderiv]
  dsimp [pictureArea,picture,X,YZ,Y,Z]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul]
  ring

theorem area_forward (R : ℝ) (dir : Base) (t : ℝ) (p a b : Space) :
    pictureArea (picture (fderiv ℝ (forward (horizontalShift R dir) (verticalShift dir) t) p a))
      (picture (fderiv ℝ (forward (horizontalShift R dir) (verticalShift dir) t) p b)) =
        pictureArea (picture a) (picture b) := by
  let h := horizontalShift R dir
  let v := verticalShift dir
  have H : ContDiff ℝ ∞ h := by
    have := Curl.smooth_coreZ R
    unfold h horizontalShift displacement localTime
    fun_prop
  have V : ContDiff ℝ ∞ v := by unfold v verticalShift mask; fun_prop
  have dh := H.differentiable (by decide)
  have dv := V.differentiable (by decide)
  have da (u : ℝ) : Differentiable ℝ (across h u) := by unfold across; fun_prop
  have dl (u : ℝ) : Differentiable ℝ (lift v u) := by unfold lift; fun_prop
  change pictureArea (picture (fderiv ℝ (across h (-1) ∘ lift v t ∘ across h 1 ∘ lift v (-t)) p a))
    (picture (fderiv ℝ (across h (-1) ∘ lift v t ∘ across h 1 ∘ lift v (-t)) p b)) = _
  rw [fderiv_comp p (da _ _) (((dl _).comp ((da _).comp (dl _))) _),
    fderiv_comp p (dl _ _) (((da _).comp (dl _)) _), fderiv_comp p (da _ _) (dl _ _)]
  simp only [ContinuousLinearMap.comp_apply,area_across dh,area_lift dv]

def tangle {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (R : ℝ) (a : SignedColor C) :=
  (isotopy R (strandStart a)).drawnTangle (collared R _) [a]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (R : ℝ) (a : SignedColor C)

theorem band_blackboard (i : Fin 1) : ((tangle R a).val.surface.band i).IsBlackboard := by
  intro p hp
  let I := isotopy R (strandStart a)
  change 0 < pictureArea (picture (fderiv ℝ (I.endpoint ∘ rectangleParam i) p (1,0)))
    (picture (fderiv ℝ (I.endpoint ∘ rectangleParam i) p (0,1)))
  have df : DifferentiableAt ℝ (rectangleParam i) p := (verticalBand i .top).smooth.differentiable (by decide) _
  rw [fderiv_comp p (I.differentiable_endpoint _) df]
  simp only [ContinuousLinearMap.comp_apply]
  exact (area_forward R (strandStart a) 1 _ _ _).symm ▸ (verticalProjection [a]).band_blackboard i p hp

def point (z : ℝ) (hz : z ∈ Icc 0 1) : (tangle R a).val.surface.CorePoint :=
  ⟨.inl (0 : Fin 1),z,hz⟩

theorem point_eta (p : (tangle R a).val.surface.CorePoint) :
    ∃ (z : ℝ) (hz : z ∈ Icc 0 1), p = point R a z hz := by
  obtain ⟨i|e,z⟩ := p
  · exact ⟨z,z.property,by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl⟩
  · exact e.elim0

theorem projectedCore (z : ℝ) : (tangle R a).val.surface.projectedCore (.inl (0 : Fin 1)) z =
    (coreAbscissa R (strandStart a) z,coreHeight R z) := by
  change picture ((isotopy R (strandStart a)).endpoint (rectangleParam (0 : Fin 1) (1/2,z))) = _
  have h : rectangleParam (0 : Fin 1) (1/2,z) = (1,0,z) := by
    rw [rectangleParam_apply]
    norm_num
  rw [h,endpoint_core]
  rfl

theorem location_injective : Function.Injective (tangle R a).val.surface.location := by
  intro p q h
  obtain ⟨x,hx,rfl⟩ := point_eta R a p
  obtain ⟨z,hz,rfl⟩ := point_eta R a q
  change (tangle R a).val.surface.projectedCore (.inl (0 : Fin 1)) x = (tangle R a).val.surface.projectedCore (.inl (0 : Fin 1)) z at h
  rw [projectedCore,projectedCore,Prod.mk.injEq] at h
  have d := coreAbscissa_sub_of_height_eq R (strandStart a) h.2
  rw [h.1,sub_self] at d
  have e : x = z := by cases u : strandStart a <;> simp [u,handed] at d <;> linarith
  subst z
  rfl

theorem smooth_coreHeight : ContDiff ℝ ∞ (coreHeight R) := by
  have := Curl.smooth_coreZ R
  simp_rw [funext (coreHeight_eq R)]
  unfold embedTime localTime
  fun_prop

theorem smooth_displacement : ContDiff ℝ ∞ (displacement R) := by
  have := Curl.smooth_coreZ R
  unfold displacement localTime
  fun_prop

theorem smooth_coreAbscissa (dir : Base) : ContDiff ℝ ∞ (coreAbscissa R dir) := by
  have := smooth_displacement R
  have := smooth_coreHeight R
  unfold coreAbscissa
  fun_prop

theorem deriv_coreHeight (z : ℝ) :
    deriv (coreHeight R) z = deriv (Curl.coreZ R) (localTime z) := by
  have ht : HasDerivAt localTime 32 z := by
    exact (mul_one (32 : ℝ)) ▸ (((hasDerivAt_id z).sub_const (1/2)).const_mul 32)
  have H := (((Curl.smooth_coreZ R).differentiable (by decide) _).hasDerivAt.comp z ht).div_const 32
  have e := (H.const_add (1/2)).deriv
  rw [funext (coreHeight_eq R)]
  simpa [embedTime,Function.comp_def] using e

theorem deriv_coreAbscissa_of_horizontal (dir : Base) {z : ℝ} (h : deriv (coreHeight R) z = 0) :
    deriv (coreAbscissa R dir) z = -handed dir := by
  have hd := ((smooth_displacement R).differentiable (by decide) z).hasDerivAt
  have hh := ((smooth_coreHeight R).differentiable (by decide) z).hasDerivAt
  have he := ((hasDerivAt_id z).add hd).deriv
  change deriv (coreHeight R) z = 1 + deriv (displacement R) z at he
  have hc := (((smooth_displacement R).differentiable (by decide) _).hasDerivAt.comp z hh)
  have H := ((hd.const_mul (handed dir)).const_add 1).sub (hc.const_mul (handed dir))
  change HasDerivAt (coreAbscissa R dir) _ z at H
  rw [H.deriv,h,mul_zero,mul_zero,sub_zero]
  linear_combination handed dir * (he.symm.trans h)

theorem tangent (z : ℝ) (hz) : (tangle R a).val.surface.tangent (point R a z hz) =
    (deriv (coreAbscissa R (strandStart a)) z,deriv (coreHeight R) z) := by
  change deriv ((tangle R a).val.surface.projectedCore (.inl (0 : Fin 1))) z = _
  rw [funext (projectedCore R a)]
  exact (((smooth_coreAbscissa R _).differentiable (by decide) z).hasDerivAt.prodMk
    (((smooth_coreHeight R).differentiable (by decide) z).hasDerivAt)).deriv

theorem heightFunction : (tangle R a).val.surface.heightFunction (.inl (0 : Fin 1)) = coreHeight R :=
  funext fun z ↦ congrArg Prod.snd (projectedCore R a z)

theorem no_crossing (p q : (tangle R a).val.surface.CorePoint) :
    ¬ (tangle R a).val.surface.Overcrossing p q :=
  fun h ↦ lt_irrefl _ ((location_injective R a h.1) ▸ h.2)

/-- Both orientations of the planar snake give standard projections. -/
def projection : StandardProjection (tangle R a).val where
  frame q := q.elim0
  flat q := q.elim0
  disjoint_frames q := q.elim0
  band_blackboard := band_blackboard R a
  annulus_blackboard q := q.elim0
  coupon_blackboard q := q.elim0
  regular p := by
    obtain ⟨z,hz,rfl⟩ := point_eta R a p
    rw [tangent]
    intro e
    have hx := congrArg Prod.fst e
    have he := deriv_coreAbscissa_of_horizontal R (strandStart a) (congrArg Prod.snd e)
    change deriv (coreAbscissa R (strandStart a)) z = 0 at hx
    rw [hx] at he
    cases u : strandStart a <;> simp [u,handed] at he
  separated_depth p q h e := (h (location_injective R a e)).elim
  double_points p q _ h := (no_crossing R a p q h).elim
  transverse p q h := (no_crossing R a p q h).elim
  interior_crossings p q h := (no_crossing R a p q h).elim
  coupon_contacts _ q := q.elim0

end

end Turaev94.RibbonGraphs.Snake
