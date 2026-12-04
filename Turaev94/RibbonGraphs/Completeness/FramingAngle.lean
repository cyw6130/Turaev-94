/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.IsotopySubdivision
public import Turaev94.RibbonGraphs.StandardPosition.NormalCoordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardTransport
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Framing angles of moving ribbon cores

Where the projected longitudinal tangent is nonzero, the picture plane and the depth
direction trivialize the normal plane to the core. In these coordinates a blackboard
framing has positive real part. Over a movie of immersed projected cores beginning
and ending in blackboard position, a continuous angle has a single integral endpoint
correction along each entire band or annular parameter interval.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Real
open scoped ContDiff Topology

noncomputable section

variable {k l : ℕ} (G : RibbonSurface k l)

theorem strandPatch_support_subset_slab (r : G.Strand) : (G.strandPatch r).support ⊆ slab := by
  intro p hp
  apply G.in_slab
  cases r with
  | inl b => exact Or.inl (Or.inl (mem_iUnion.mpr ⟨b,hp⟩))
  | inr a => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a,hp⟩))

/-- Coordinates of a point on the core inside the parameter square. -/
def coreChartParameter : G.Strand → ℝ → ℝ × ℝ
  | .inl _, s => (1/2,s)
  | .inr _, s => (s,1/2)

theorem coreChartParameter_mem (r : G.Strand) (s : unitInterval) :
    G.coreChartParameter r s.val ∈ unitSquare := by
  have mid : (1/2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  cases r with
  | inl _ => exact ⟨mid,s.property⟩
  | inr _ => exact ⟨s.property,mid⟩

/-- Tangent in the increasing longitudinal chart parameter. -/
def longitudinalParameter : G.Strand → ℝ × ℝ
  | .inl _ => (0,1)
  | .inr _ => (1,0)

/-- Transverse tangent ordered before the longitudinal tangent in the chart orientation. -/
def transverseParameter : G.Strand → ℝ × ℝ
  | .inl _ => (1,0)
  | .inr _ => (0,-1)

/-- Differential of a transported chart at a material point on the core. -/
def materialChartDerivative (I : AmbientIsotopy) (r : G.Strand) (u : ℝ × ℝ) (q : unitInterval × unitInterval) : Space :=
  let P := G.strandPatch r
  let x := G.coreChartParameter r q.2.val
  fderiv ℝ (I.timeMap q.1.val) (P.param x) (fderiv ℝ P.param x u)

private theorem continuous_materialChartDerivative (I : AmbientIsotopy) (r : G.Strand) (u : ℝ × ℝ) :
    Continuous (G.materialChartDerivative I r u) := by
  let P := G.strandPatch r
  have hx : Continuous fun q : unitInterval × unitInterval ↦ G.coreChartParameter r q.2.val := by
    cases r with
    | inl _ => exact continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)
    | inr _ => exact (continuous_subtype_val.comp continuous_snd).prodMk continuous_const
  exact (I.continuous_spatial_derivative.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (P.smooth.continuous.comp hx))).clm_apply (((P.smooth.continuous_fderiv (by decide)).comp hx).clm_apply continuous_const)

/-- The real component is the signed picture Jacobian. The imaginary component measures the
transverse vector in the perpendicular direction determined by the depth axis. -/
def framingCoefficient (I : AmbientIsotopy) (r : G.Strand) (q : unitInterval × unitInterval) : ℂ :=
  let v := G.materialChartDerivative I r (G.longitudinalParameter r) q
  let w := G.materialChartDerivative I r (G.transverseParameter r) q
  ⟨pictureArea (picture w) (picture v),
    (v.1^2 + v.2.2^2)*w.2.1 - v.2.1*(w.1*v.1 + w.2.2*v.2.2)⟩

theorem continuous_framingCoefficient (I : AmbientIsotopy) (r : G.Strand) :
    Continuous (G.framingCoefficient I r) := by
  let v := G.materialChartDerivative I r (G.longitudinalParameter r)
  let w := G.materialChartDerivative I r (G.transverseParameter r)
  have hv : Continuous v := G.continuous_materialChartDerivative ..
  have hw : Continuous w := G.continuous_materialChartDerivative ..
  exact Complex.equivRealProdCLM.symm.continuous.comp (((hw.fst.mul hv.snd.snd).sub (hw.snd.snd.mul hv.fst)).prodMk
    ((((hv.fst.pow 2).add (hv.snd.snd.pow 2)).mul hw.snd.fst).sub
      (hv.snd.fst.mul ((hw.fst.mul hv.fst).add (hw.snd.snd.mul hv.snd.snd)))))

/-- The projected tangent of a material core at a given time and parameter. -/
def materialPictureTangent (I : AmbientIsotopy) (r : G.Strand) (q : unitInterval × unitInterval) :
    ℝ × ℝ := picture (G.materialChartDerivative I r (G.longitudinalParameter r) q)

theorem materialPictureTangent_eq_deriv (I : AmbientIsotopy) (r : G.Strand) (q : unitInterval × unitInterval) :
    G.materialPictureTangent I r q = deriv (fun s ↦ picture (I.timeMap q.1.val (G.coreCurve r s))) q.2.val := by
  let P := G.strandPatch r
  have input : HasDerivAt (G.coreChartParameter r) (G.longitudinalParameter r) q.2.val := by
    cases r with
    | inl _ => exact (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    | inr _ => exact (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have core := ((P.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ input)
  have moved := ((I.contDiff_timeMap q.1.val).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ core
  have projected := moved.fst.prodMk moved.snd.snd
  have hd := (HasFDerivAt.hasDerivAt (x := q.2.val) projected).deriv.symm
  cases r <;> simpa [materialPictureTangent,materialChartDerivative,picture,coreCurve,strandPatch,coreChartParameter,P,
    Function.comp_def] using hd

theorem framingCoefficient_ne_zero (I : AmbientIsotopy) (r : G.Strand) (q : unitInterval × unitInterval)
    (regular : G.materialPictureTangent I r q ≠ 0) : G.framingCoefficient I r q ≠ 0 := by
  let x := G.coreChartParameter r q.2.val
  let P := G.strandPatch r
  let L := (fderiv ℝ (I.timeMap q.1.val) (P.param x)).comp (fderiv ℝ P.param x)
  have hx := G.coreChartParameter_mem r q.2
  have hs := G.strandPatch_support_subset_slab r (mem_image_of_mem P.param hx)
  have hi : Function.Injective L := by
    apply Function.Injective.comp _ (P.immersion x hx)
    have eq : (I.atTime q.1.val q.1.property).endpoint = I.timeMap q.1.val := funext (fun p ↦ I.atTime_endpoint _ _ p)
    rw [← eq]
    exact (I.atTime _ _).fderiv_endpoint_injective hs
  let v := L (G.longitudinalParameter r)
  let w := L (G.transverseParameter r)
  have pv : (v.1,v.2.2) ≠ (0,0) := regular
  have hd : v.1^2+v.2.2^2 ≠ 0 := fun e ↦ pv (Prod.ext
    (by nlinarith only [e,sq_nonneg v.2.2,sq_nonneg v.1])
    (by nlinarith only [e,sq_nonneg v.2.2,sq_nonneg v.1]))
  intro eq
  have re : w.1*v.2.2 - w.2.2*v.1 = 0 := congrArg Complex.re eq
  have im : (v.1^2+v.2.2^2)*w.2.1 - v.2.1*(w.1*v.1+w.2.2*v.2.2) = 0 := congrArg Complex.im eq
  let a := (w.1*v.1+w.2.2*v.2.2)/(v.1^2+v.2.2^2)
  have mulv : w = a • v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change w.1 = _ / _ * v.1
      field_simp [hd]
      linear_combination v.2.2 * re
    · change w.2.1 = _ / _ * v.2.1
      field_simp [hd]
      linear_combination im
    · change w.2.2 = _ / _ * v.2.2
      field_simp [hd]
      linear_combination -v.1 * re
  have dep := hi (show L (G.transverseParameter r) = L (a • G.longitudinalParameter r) from (L.map_smul a _ ▸ mulv))
  cases r with
  | inl _ => simpa [transverseParameter,longitudinalParameter] using congrArg Prod.fst dep
  | inr _ => simpa [transverseParameter,longitudinalParameter] using congrArg Prod.snd dep

private theorem framingCoefficient_re (I : AmbientIsotopy) (r : G.Strand) (q : unitInterval × unitInterval) :
    let P := G.strandPatch r
    let x := G.coreChartParameter r q.2.val
    let L := (fderiv ℝ (I.timeMap q.1.val) (P.param x)).comp (fderiv ℝ P.param x)
    (G.framingCoefficient I r q).re = pictureArea (picture (L (1,0))) (picture (L (0,1))) := by
  intro P x L
  change pictureArea (picture (L (G.transverseParameter r))) (picture (L (G.longitudinalParameter r))) = _
  cases r with
  | inl _ => rfl
  | inr _ =>
    change pictureArea (picture (L (0,-1))) (picture (L (1,0))) = _
    rw [show ((0,-1) : ℝ × ℝ) = -(0,1) by simp,map_neg]
    simp only [pictureArea,picture,Prod.fst_neg,Prod.snd_neg]
    ring

private theorem materialChartDerivative_atTime (I : AmbientIsotopy) (r : G.Strand) (τ u : unitInterval)
    (hc : (I.atTime τ.val τ.property).Collared) (v : ℝ × ℝ) :
    let H := (I.atTime τ.val τ.property).mapSurface G hc
    G.materialChartDerivative I r v (τ,u) = fderiv ℝ (H.strandPatch r).param (H.strandCenter r u.val) v := by
  intro H
  have eq : (I.atTime τ.val τ.property).endpoint = I.timeMap τ.val := funext (fun p ↦ I.atTime_endpoint _ _ p)
  have param : (H.strandPatch r).param = (I.atTime τ.val τ.property).endpoint ∘ (G.strandPatch r).param := by
    cases r <;> rfl
  have center : H.strandCenter r u.val = G.coreChartParameter r u.val := by cases r <;> rfl
  rw [param,center,eq,fderiv_comp _ ((I.contDiff_timeMap _).differentiable (by decide) _)
    ((G.strandPatch r).smooth.differentiable (by decide) _)]
  rfl

/-- At a collared sample the real part of the material framing is exactly the
central picture Jacobian used in the blackboard thinning theorem. -/
theorem framingCoefficient_re_atTime (I : AmbientIsotopy) (r : G.Strand) (τ u : unitInterval)
    (hc : (I.atTime τ.val τ.property).Collared) :
    let H := (I.atTime τ.val τ.property).mapSurface G hc
    (G.framingCoefficient I r (τ,u)).re = projectedJacobian (H.strandPatch r).param (H.strandCenter r u.val) := by
  intro H
  rw [G.framingCoefficient_re]
  exact congrArg₂ (fun a b ↦ pictureArea (picture a) (picture b))
    (G.materialChartDerivative_atTime I r τ u hc (1,0)) (G.materialChartDerivative_atTime I r τ u hc (0,1))

/-- On an immersed sample the temporal coefficient and the spatial coefficient
of the moved material ribbon have the same argument. Their precise scale is
the squared speed of the projected core, also for an annular chart. -/
theorem framingCoefficient_eq_speed_mul_atTime (I : AmbientIsotopy) (r : G.Strand) (τ u : unitInterval)
    (hc : (I.atTime τ.val τ.property).Collared) (reg : G.materialPictureTangent I r (τ,u) ≠ 0) :
    let H := (I.atTime τ.val τ.property).mapSurface G hc
    let T := deriv (H.coreCurve r) u.val
    let b := StandardPosition.frameCoefficients T (H.materialWidth r u.val)
    G.framingCoefficient I r (τ,u) = (StandardPosition.pictureSpeedSq T : ℂ) * b ∧
      (G.framingCoefficient I r (τ,u)).arg = b.arg := by
  intro H T b
  let W := H.materialWidth r u.val
  have derivative := G.materialChartDerivative_atTime I r τ u hc
  have tangent : G.materialChartDerivative I r (G.longitudinalParameter r) (τ,u) = T := by
    rw [derivative]
    dsimp only [T]
    erw [H.core_velocity_chart]
    cases r <;> rfl
  have width : G.materialChartDerivative I r (G.transverseParameter r) (τ,u) = W := by
    rw [derivative]
    cases r with
    | inl b => rfl
    | inr j =>
      change (fderiv ℝ (H.annulus j).param (u.val,1/2)) (0,-1) = -_
      rw [show ((0,-1) : ℝ × ℝ) = -(0,1) by simp, map_neg]
  have pos := StandardPosition.pictureSpeedSq_pos (show picture T ≠ 0 from tangent ▸ reg)
  have scale : G.framingCoefficient I r (τ,u) = (StandardPosition.pictureSpeedSq T : ℂ) * b := by
    unfold framingCoefficient
    rw [tangent,width]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      change _ = _ * (_ / StandardPosition.pictureSpeedSq T)
      field_simp [pos.ne']
      rfl
    · rw [Complex.im_ofReal_mul]
      change _ = _ * (W.2.1 - (_ / StandardPosition.pictureSpeedSq T)*T.2.1)
      field_simp [pos.ne']
      dsimp [StandardPosition.pictureSpeedSq]
      ring
  exact ⟨scale,scale ▸ Complex.arg_real_mul b pos⟩

private theorem framingCoefficient_pos_at_ends (I : AmbientIsotopy) (r : G.Strand)
    (start : (G.strandPatch r).IsBlackboard)
    (finish : (I.mapPatch (G.strandPatch r) (G.strandPatch_support_subset_slab r)).IsBlackboard)
    (s : unitInterval) :
    0 < (G.framingCoefficient I r (0,s)).re ∧ 0 < (G.framingCoefficient I r (1,s)).re := by
  let P := G.strandPatch r
  let x := G.coreChartParameter r s.val
  have hx := G.coreChartParameter_mem r s
  have hs := G.strandPatch_support_subset_slab r (mem_image_of_mem P.param hx)
  have he : EqOn (I.timeMap 0) id slab := I.start
  have hd := fderivWithin_congr' (𝕜 := ℝ) he hs
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_slab _ hs) ((I.contDiff_timeMap 0).differentiable (by decide) _),
    fderivWithin_eq_fderiv (uniqueDiffOn_slab _ hs) differentiableAt_id,fderiv_id] at hd
  rw [framingCoefficient_re,framingCoefficient_re]
  constructor
  · change 0 < pictureArea (picture ((fderiv ℝ (I.timeMap 0) (P.param x)) _))
      (picture ((fderiv ℝ (I.timeMap 0) (P.param x)) _))
    rw [hd]
    exact start x hx
  · have e := finish x hx
    change 0 < pictureArea (picture ((fderiv ℝ (I.endpoint ∘ P.param) x) _))
      (picture ((fderiv ℝ (I.endpoint ∘ P.param) x) _)) at e
    rw [fderiv_comp _ (I.differentiable_endpoint _) (P.smooth.differentiable (by decide) _)] at e
    exact e

/-- The unit phase of the actual framing in the normal plane of the material core. -/
def framingPhase (I : AmbientIsotopy) (r : G.Strand) (q : unitInterval × unitInterval)
    (reg : G.materialPictureTangent I r q ≠ 0) : Circle :=
  let z := G.framingCoefficient I r q
  have hz := G.framingCoefficient_ne_zero I r q reg
  ⟨(‖z‖ : ℂ)⁻¹ * z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩

private theorem framingPhase_seam (I : AmbientIsotopy) (a : Fin G.annuli) (t : unitInterval) (h₀ h₁) :
    G.framingPhase I (.inr a) (t,0) h₀ = G.framingPhase I (.inr a) (t,1) h₁ := by
  let P := G.annulus a
  let x : ℝ × ℝ := (0,1/2)
  let step : ℝ × ℝ := (1,0)
  have inner : x.2 ∈ Ioo (0 : ℝ) 1 := by norm_num [x]
  have eq : (fun y ↦ P.param (y+step)) =ᶠ[𝓝 x] P.param := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds inner.1 inner.2)] with y hy
    change P.param (y.1+1,y.2+0) = P.param y
    rw [add_zero]
    exact P.periodic y.2 (Ioo_subset_Icc_self hy) y.1
  have jac := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at jac
  have xx : x+step = (1,1/2) := by simp [x,step]
  have pos := eq.eq_of_nhds
  change P.param (x+step) = P.param x at pos
  rw [xx] at jac pos
  have col (u : ℝ × ℝ) :
      G.materialChartDerivative I (.inr a) u (t,0) = G.materialChartDerivative I (.inr a) u (t,1) := by
    change fderiv ℝ (I.timeMap t.val) (P.param x) ((fderiv ℝ P.param x) u) =
      fderiv ℝ (I.timeMap t.val) (P.param (1,1/2)) ((fderiv ℝ P.param (1,1/2)) u)
    rw [jac,pos]
  have e : G.framingCoefficient I (.inr a) (t,0) = G.framingCoefficient I (.inr a) (t,1) := by
    simp only [framingCoefficient,col]
  apply Subtype.ext
  change (_ : ℂ)⁻¹ * G.framingCoefficient I (.inr a) (t,0) = _
  simp only [framingPhase,e]

/-- Lift the framing angle continuously over the whole time-parameter square. At the
second blackboard time the principal angle differs from the lift by the same integer
number of turns at every point of the strand. -/
theorem exists_framing_angle (I : AmbientIsotopy) (r : G.Strand)
    (regular : ∀ q, G.materialPictureTangent I r q ≠ 0)
    (initial : (G.strandPatch r).IsBlackboard)
    (terminal : (I.mapPatch (G.strandPatch r) (G.strandPatch_support_subset_slab r)).IsBlackboard) :
    let φ q := G.framingPhase I r q (regular q)
    ∃ (θ : C(unitInterval × unitInterval, ℝ)) (n : ℤ),
      (∀ q, Circle.exp (θ q) = φ q) ∧ (∀ s, θ (0,s) = (φ (0,s) : ℂ).arg) ∧
      (∀ s, θ (1,s) = (φ (1,s) : ℂ).arg + n*(2*π)) ∧
      (∀ a : Fin G.annuli, r = .inr a → ∀ t, θ (t,0) = θ (t,1)) := by
  intro φ
  have end_frames := G.framingCoefficient_pos_at_ends I r initial terminal
  let f := G.framingCoefficient I r
  have hc := G.continuous_framingCoefficient I r
  have hn q : f q ≠ 0 := G.framingCoefficient_ne_zero I r q (regular q)
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact ((Complex.continuous_ofReal.comp hc.norm).inv₀ (fun q ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn q)))).mul hc
  let H : C(unitInterval × unitInterval, Circle) := ⟨φ,hφ⟩
  have arg (t : unitInterval) (pos : ∀ s, 0 < (f (t,s)).re) :
      Continuous (fun s ↦ (φ (t,s) : ℂ).arg) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have c : Continuous (fun u : unitInterval ↦ (φ (t,u) : ℂ)) :=
      continuous_subtype_val.comp (hφ.comp (continuous_const.prodMk continuous_id))
    have mem : (φ (t,s) : ℂ) ∈ Complex.slitPlane := by
      left
      change 0 < ((‖f (t,s)‖ : ℂ)⁻¹ * f (t,s)).re
      rw [← Complex.ofReal_inv,Complex.re_ofReal_mul]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hn _))) (pos _)
    exact (Complex.continuousAt_arg mem).comp (f := fun u : unitInterval ↦ (φ (t,u) : ℂ)) c.continuousAt
  let f₀ : C(unitInterval,ℝ) := ⟨_, arg 0 (fun s ↦ (end_frames s).1)⟩
  have start (s : unitInterval) : H (0,s) = Circle.exp (f₀ s) := (Circle.exp_arg _).symm
  let θ := Circle.isCoveringMap_exp.liftHomotopy H f₀ start
  have lift q : Circle.exp (θ q) = φ q := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f₀ start) q
  obtain ⟨n,base⟩ := Circle.exp_eq_exp.mp ((lift (1,0)).trans (Circle.exp_arg _).symm)
  have first := Circle.isCoveringMap_exp.liftHomotopy_zero H f₀ start
  refine ⟨θ,n,lift,first, ?_, ?_⟩
  · apply congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (θ.continuous.comp (continuous_const.prodMk continuous_id))
    ((arg 1 (fun s ↦ (end_frames s).2)).add continuous_const) ?_ (0 : unitInterval) base)
    ext1 s
    exact (lift (1,s)).trans ((Circle.exp_arg _).symm.trans (Circle.exp_eq_exp.mpr ⟨n,rfl⟩).symm)

  · rintro a rfl
    have seam t : φ (t,0) = φ (t,1) := G.framingPhase_seam I a t _ _
    apply congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (θ.continuous.comp (continuous_id.prodMk continuous_const))
      (θ.continuous.comp (continuous_id.prodMk continuous_const)) ?_ (0 : unitInterval) ?_)
    · exact funext (fun t ↦ (lift (t,0)).trans ((seam t).trans (lift (t,1)).symm))
    · exact (first 0).trans ((congrArg (fun z : Circle ↦ (z : ℂ).arg) (seam 0)).trans (first 1).symm)

/-- Concentrate the full turns of the transverse framing into any prescribed time
interval. The homotopy fixes both end framings and descends across the annular seam.
Its final phase lies in the blackboard half-plane outside the chosen interval. -/
theorem exists_localized_framing_homotopy (I : AmbientIsotopy) (r : G.Strand)
    (regular : ∀ q, G.materialPictureTangent I r q ≠ 0)
    (initial : (G.strandPatch r).IsBlackboard)
    (terminal : (I.mapPatch (G.strandPatch r) (G.strandPatch_support_subset_slab r)).IsBlackboard)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    let φ q := G.framingPhase I r q (regular q)
    let β (q : unitInterval × unitInterval) := (1-q.1.val) * (φ (0,q.2) : ℂ).arg + q.1.val * (φ (1,q.2) : ℂ).arg
    ∃ (H : C(unitInterval × (unitInterval × unitInterval), Circle)) (n : ℤ),
      (∀ q, H (0,q) = φ q) ∧
      (∀ u s, H (u,(0,s)) = φ (0,s) ∧ H (u,(1,s)) = φ (1,s)) ∧
      (∀ q, H (1,q) = Circle.exp (β q + n*(2*π)*Real.smoothTransition ((q.1.val-a)/(b-a)))) ∧
      (∀ q, q.1.val ∉ Ioo a b → 0 < (H (1,q) : ℂ).re) ∧
      ∀ i : Fin G.annuli, r = .inr i → ∀ u t, H (u,(t,0)) = H (u,(t,1)) := by
  intro φ β
  obtain ⟨θ,n,lift,first,last,seam⟩ := G.exists_framing_angle I r regular initial terminal
  change ∀ s, θ (0,s) = (φ (0,s) : ℂ).arg at first
  change ∀ s, θ (1,s) = (φ (1,s) : ℂ).arg + n*(2*π) at last
  change ∀ q, Circle.exp (θ q) = φ q at lift
  let turn (t : ℝ) := (n : ℝ)*(2*π)*Real.smoothTransition ((t-a)/(b-a))
  let target (q : unitInterval × unitInterval) := β q + turn q.1.val
  have args₀ : Continuous (fun s ↦ (φ (0,s) : ℂ).arg) := by
    rw [show (fun s ↦ (φ (0,s) : ℂ).arg) = (fun s ↦ θ (0,s)) from (funext first).symm]
    exact θ.continuous.comp (continuous_const.prodMk continuous_id)
  have args₁ : Continuous (fun s ↦ (φ (1,s) : ℂ).arg) := by
    have e (s) : θ (1,s) - n*(2*π) = (φ (1,s) : ℂ).arg := by rw [last]; ring
    rw [← funext e]
    exact (θ.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const
  have ctime : Continuous (fun q : unitInterval × unitInterval ↦ q.1.val) := continuous_subtype_val.comp continuous_fst
  have cβ : Continuous β := ((continuous_const.sub ctime).mul (args₀.comp continuous_snd)).add
    (ctime.mul (args₁.comp continuous_snd))
  have ht : Continuous turn := continuous_const.mul (Real.smoothTransition.continuous.comp
    ((continuous_id.sub continuous_const).div_const _))
  let H : C(unitInterval × (unitInterval × unitInterval), Circle) :=
    ⟨fun p ↦ Circle.exp ((1-p.1.val)*θ p.2 + p.1.val*target p.2),
      Circle.exp.continuous.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (θ.continuous.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
          ((cβ.add (ht.comp ctime)).comp continuous_snd)))⟩
  have lo {t : ℝ} (h : t ≤ a) : turn t = 0 := by
    simp [turn,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr hab).le)]
  have hi {t : ℝ} (h : b ≤ t) : turn t = n*(2*π) := by
    dsimp only [turn]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right h _)),mul_one]
  have interpolate (u x : ℝ) : (1-u)*x+u*x = x := by ring
  have endH q : H (1,q) = Circle.exp (target q) := by simp [H]
  refine ⟨H,n,fun q ↦ by simpa [H] using lift q, ?_,endH, ?_, ?_⟩
  · intro u s
    constructor
    · change Circle.exp ((1-u.val)*θ (0,s) + u.val*target (0,s)) = _
      simp only [target,β,Set.Icc.coe_zero,sub_zero,one_mul,zero_mul,add_zero,lo ha,← first,interpolate,lift]
    · change Circle.exp ((1-u.val)*θ (1,s) + u.val*target (1,s)) = _
      simp only [target,β,Set.Icc.coe_one,sub_self,zero_mul,one_mul,zero_add,hi hb,← last,interpolate,lift]
  · intro q h
    have re (t : unitInterval) (pos : 0 < (G.framingCoefficient I r (t,q.2)).re) : 0 < (φ (t,q.2) : ℂ).re := by
      change 0 < ((‖G.framingCoefficient I r (t,q.2)‖ : ℂ)⁻¹ * _).re
      rw [← Complex.ofReal_inv,Complex.re_ofReal_mul]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (G.framingCoefficient_ne_zero I r _ (regular _)))) pos
    have ends := G.framingCoefficient_pos_at_ends I r initial terminal q.2
    have A := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re 0 ends.1)))
    have B := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re 1 ends.2)))
    have mid : β q ∈ Ioo (-(π/2)) (π/2) := (convex_Ioo _ _ A B (sub_nonneg.mpr q.1.property.2)
      q.1.property.1 (sub_add_cancel _ _))
    have eq : H (1,q) = Circle.exp (β q) := by
      rw [endH]
      dsimp only [target]
      rcases le_or_gt q.1.val a with l | l
      · rw [lo l,add_zero]
      · rw [hi (le_of_not_gt (fun u ↦ h ⟨l,u⟩)),Circle.exp_add,Circle.exp_int_mul_two_pi,mul_one]
    rw [eq,Circle.coe_exp,Complex.exp_mul_I]
    simpa [← Complex.ofReal_cos,← Complex.ofReal_sin] using Real.cos_pos_of_mem_Ioo mid
  · rintro i rfl u t
    have φeq v : φ (v,0) = φ (v,1) := G.framingPhase_seam I i v _ _
    change Circle.exp _ = Circle.exp _
    simp only [target,β,seam i rfl,φeq]

end

end Turaev94.RibbonGraphs.RibbonSurface
