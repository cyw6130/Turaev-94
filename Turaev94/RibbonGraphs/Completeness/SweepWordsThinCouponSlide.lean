/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponSlide
public import Turaev94.RibbonGraphs.Completeness.PolygonalSweep
public import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardStability
public import Turaev94.RibbonGraphs.Completeness.FeatureStability
public import Turaev94.RibbonGraphs.Completeness.CoreSlicing
import Turaev94.RibbonGraphs.ProjectionProofs.CouponCutsExterior
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Projected contacts during a fixed-coupon slide

Localize the elementary slide away from the depth plane of the coupon. Its
moving band has height equal to the material parameter and constant positive
projected Jacobian. An open set of times still puts its midpoint inside every
centered vertical shrinking of the coupon. This is the strand pass of I.4.9.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set Filter ElementaryCoupon LateralPlacement
open scoped Topology ContDiff

/-- A collared slide fixes a neighborhood of the entire coupon plane. Its
strand has no height critical points and passes through every vertically
thinned frame in projection at times outside any prescribed finite set. -/
theorem exists_slide_through_centered_frames (k l : ℕ) (sign : CrossingSign) (dir : Base) :
    let B := band k l true sign dir
    ∃ I : AmbientIsotopy,
      (∀ τ (p : Space), p.2.1 = 0 → (fun x ↦ I.forward (τ,x)) =ᶠ[𝓝 p] id) ∧
      (∀ τ (p : Space), p.2.2 ≤ 1/12 ∨ 1-1/12 ≤ p.2.2 → I.forward (τ,p) = p) ∧
      (∀ p, I.endpoint (B.param p) = (band k l false sign dir).param p) ∧
      (∀ τ p, (I.forward (τ,B.param p)).2.2 = p.2 ∧
        projectedJacobian (fun a ↦ I.forward (τ,B.param a)) p = 1/5) ∧
      ∀ T : Finset unitInterval, ∃ x ∉ T, ∀ F : CouponFrame,
        F.left = 0 → F.right = span k l → (F.bottom+F.top)/2 = 1/2 →
        picture (I.forward ((x:unitInterval).val,B.param (1/2,1/2))) ∈ F.rectangle := by
  intro B
  let v (p : ℝ × ℝ) := Real.smoothTransition (2*p.1^2-1) * velocity k l sign p
  have sm : ContDiff ℝ ∞ v := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_fst.pow 2)).sub contDiff_const)).mul (contDiff_velocity k l sign)
  have col (y z : ℝ) (h : z ≤ 1/12 ∨ 1-1/12 ≤ z) : v (y,z) = 0 := by
    dsimp only [v]
    rw [velocity_collar k l sign y h,mul_zero]
  let I := shearIsotopy 0 v contDiff_const sm
    (fun y ↦ col y 0 (.inl (by norm_num))) (fun y ↦ col y 1 (.inr (by norm_num)))
  have act (τ : ℝ) (p : Space) : I.forward (τ,p) = (p.1+τ*v p.2,p.2) := by
    simp [I,shearIsotopy,depthShift,across]
  have along (z : ℝ) : v (depth sign z,z) = horizontal k l false z-horizontal k l true z := by
    by_cases hz : z ≤ 1/12 ∨ 1-1/12 ≤ z
    · rw [col _ _ hz,horizontal_collar k l hz,sub_self]
    · push Not at hz
      have dep : depth sign z = lane sign := by
        rw [depth,profile_middle (by norm_num : (0:ℝ)<1/12) hz.1.le hz.2.le,mul_one]
      have sq : (depth sign z)^2 = 1 := by rw [dep,pow_two,lane_sq]
      simp only [v,sq,velocity_at_band]
      norm_num [Real.smoothTransition.one_of_one_le]
  let h (τ z : ℝ) := horizontal k l true z + τ*(horizontal k l false z-horizontal k l true z)
  have motion (τ : ℝ) : (fun a ↦ I.forward (τ,B.param a)) =
      shiftedParam (0 : Fin 1) (h τ) (depth sign) := by
    funext ⟨u,z⟩
    change I.forward (τ,shiftedParam (0 : Fin 1) _ _ (u,z)) = _
    rw [act,shiftedParam_apply,shiftedParam_apply]
    change (_,depth sign z,z) = (_,depth sign z,z)
    refine Prod.ext ?_ rfl
    dsimp only
    rw [along]
    dsimp only [h]
    ring
  have endpoint (p) : I.endpoint (B.param p) = (band k l false sign dir).param p := by
    change I.forward (1,B.param p) = _
    rw [congrFun (motion 1) p]
    obtain ⟨u,z⟩ := p
    change shiftedParam _ _ _ (u,z) = shiftedParam _ _ _ (u,z)
    simp [shiftedParam_apply,h]
  refine ⟨I,?_,?_,endpoint,?_,?_⟩
  · intro τ p hp
    have nb : ∀ᶠ x : Space in 𝓝 p, 2*x.2.1^2-1 < 0 :=
      (show Continuous (fun x : Space ↦ 2*x.2.1^2-1) by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simp [hp])
    filter_upwards [nb] with x hx
    simp [act,v,Real.smoothTransition.zero_of_nonpos hx.le]
  · intro τ p hp
    simp [act,col _ _ hp]
  · intro τ p
    have hs : ContDiff ℝ ∞ (h τ) := (contDiff_horizontal k l true).add (contDiff_const.mul
      ((contDiff_horizontal k l false).sub (contDiff_horizontal k l true)))
    constructor
    · rw [congrFun (motion τ) p,shiftedParam_apply]
    · rw [motion,projectedJacobian,shiftedParam_fderiv _ hs (contDiff_depth sign)]
      norm_num [pictureArea,picture,verticalLinear,shiftLinear]
  · intro T
    let p := B.param (1/2,1/2)
    let X (x : unitInterval) := (I.forward (x.val,p)).1
    have cont : Continuous X := (I.smooth.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).fst
    have ends := band_at_coupon k l sign dir (1/2) (1/2) (by constructor <;> norm_num)
      (by constructor <;> norm_num)
    have lo : X 1 < 0 := by
      change (I.endpoint p).1 < 0
      rw [show p = B.param (1/2,1/2) from rfl,endpoint]
      exact ends.2.1
    have high : span k l < X 0 := by simpa [X,act,p,B] using ends.1
    have width := span_pos k l
    obtain ⟨τ,hit⟩ := intermediate_value_univ 1 0 cont
      (show span k l/2 ∈ Icc (X 1) (X 0) by constructor <;> linarith only [lo,high,width])
    have inside : X τ ∈ Ioo 0 (span k l) := by rw [hit]; constructor <;> linarith only [width]
    have many : {x | X x ∈ Ioo 0 (span k l)}.Infinite :=
      infinite_of_mem_nhds τ (cont.continuousAt (isOpen_Ioo.mem_nhds inside))
    obtain ⟨x,hx,off⟩ := many.exists_notMem_finset T
    refine ⟨x,off,fun F left right center ↦ ?_⟩
    have z : (I.forward (x.val,p)).2.2 = 1/2 := by
      change (I.forward (x.val,B.param (1/2,1/2))).2.2 = _
      rw [congrFun (motion x.val) (1/2,1/2),shiftedParam_apply]
    refine ⟨?_,?_⟩
    · change X x ∈ Icc F.left F.right
      rw [left,right]
      exact Ioo_subset_Icc_self hx
    · change (I.forward (x.val,p)).2.2 ∈ Icc F.bottom F.top
      rw [z,← center]
      constructor <;> linarith only [F.height_pos]

end Turaev94.RibbonGraphs.CouponSlide

namespace Turaev94.RibbonGraphs

namespace StandardProjection

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- Every interior strand point at a coupon's center height must clear the
entire horizontal span, independently of the half-height of the frame. -/
theorem outside_coupon_span_at_center (D : StandardProjection G) (p : G.surface.CorePoint)
    (interior : G.surface.InteriorParameter p) (q : Fin G.surface.coupons)
    (height : (G.surface.location p).2 = ((D.frame q).bottom + (D.frame q).top)/2) :
    (G.surface.location p).1 ∉ Icc (D.frame q).left (D.frame q).right := by
  intro inSpan
  apply interior.not_attached q
  apply (D.coupon_contacts p q).mp
  refine ⟨inSpan,?_⟩
  rw [height]
  constructor <;> linarith only [(D.frame q).height_pos]

/-- Dense samples with fixed space cores and frames exclude visits to the
open frame interior in the original movie. Only the existence of the sample's
standard projection is needed. Boundary contacts and approximating sweeps
require their own clearance argument. -/
theorem outside_open_frame_of_dense_fixed_core_samples (I : AmbientIsotopy)
    (hc : ∀ τ : unitInterval, (I.atTime τ.val τ.property).Collared)
    (F : Fin G.surface.coupons → CouponFrame) :
    let M (τ : unitInterval) := I.timeSurface G τ.val τ.property (hc τ)
    Dense {τ | ∃ (J : AmbientIsotopy) (hj : J.FixesCollars)
      (D : StandardProjection ((M τ).moved J hj)), D.frame = F ∧
      ∀ i u, (M τ).surface.AdmissibleParameter i u →
        ((M τ).moved J hj).surface.coreCurve i u = (M τ).surface.coreCurve i u} →
    ∀ τ (p : G.surface.CorePoint), G.surface.InteriorParameter p → ∀ q,
      picture (I.forward ((τ : unitInterval).val,G.surface.coreCurve p.1 p.2.val)) ∉
        Ioo (F q).left (F q).right ×ˢ Ioo (F q).bottom (F q).top := by
  intro M dense τ p hp q hit
  let point := G.surface.coreCurve p.1 p.2.val
  let loc (u : unitInterval) := picture (I.forward (u.val,point))
  have cont : Continuous loc := (continuous_fst.prodMk continuous_snd.snd).comp
    (I.smooth.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  obtain ⟨u,sample,inside⟩ := dense.inter_nhds_nonempty
    (cont.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hit))
  obtain ⟨J,hj,E,fr,core⟩ := sample
  let H := (M u).moved J hj
  have hu : p.2.val ∈ H.surface.coreDomain p.1 := by obtain ⟨_ | _,v⟩ := p <;> exact v.property
  let r : H.surface.CorePoint := ⟨p.1,p.2.val,hu⟩
  have inter : H.surface.InteriorParameter r := by obtain ⟨_ | _,v⟩ := p <;> exact hp
  have par : (M u).surface.AdmissibleParameter p.1 p.2.val :=
    (M u).surface.admissibleParameter_of_mem_Icc _ (G.surface.coreParam_mem_Icc p)
  have eq : H.surface.location r = loc u := by
    change picture (H.surface.coreCurve p.1 p.2.val) = _
    rw [core _ _ par]
    obtain ⟨b | j,v⟩ := p <;> exact congrArg picture (I.atTime_endpoint u.val u.property _)
  apply inter.not_attached q ((E.coupon_contacts r q).mp ?_)
  rw [fr,eq]
  exact ⟨Ioo_subset_Icc_self inside.1,Ioo_subset_Icc_self inside.2⟩

end StandardProjection

namespace SweepEdge

open Set

/-- A single swept straight edge with positive height velocity at every time.
Both end diagrams avoid the old coupon rectangle. On an open interval of
intermediate times the interior of the edge crosses the center segment, even
when the frame is given arbitrarily small positive half-height. -/
theorem exists_sweep_through_coupon_center_segment :
    ∃ E : SweepEdge,
      (∀ t ∈ Icc (0:ℝ) 1, 0 < E.dz.eval t) ∧
      (∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ ({0,1} : Set ℝ),
        picture (E.point t u) ∉ Icc (1:ℝ) 2 ×ˢ Icc (7/16:ℝ) (9/16)) ∧
      ∀ t ∈ Ioo (1/3:ℝ) (1/2), ∃ u ∈ Ioo (0:ℝ) 1,
        (E.point t u).2.1 = 1 ∧ ∀ F : CouponFrame, F.left = 1 → F.right = 2 →
          (F.bottom+F.top)/2 = 1/2 → picture (E.point t u) ∈ F.rectangle := by
  let E : SweepEdge := ⟨(0,1,1/4),(0,1,3/4),(8,1,7/8)⟩
  have point (t u : ℝ) : E.point t u = (8*t*u,1,1/4+u*(1/2+t/8)) := by
    rw [E.point_eq]
    norm_num [E,dx,dy,dz,delta]
    constructor
    · ring
    · left
      ring
  refine ⟨E,?_,?_,?_⟩
  · intro t ht
    norm_num [E,dz,delta]
    linarith only [ht.1]
  · intro u _ t ht hit
    rw [point] at hit
    obtain ⟨hx,hz⟩ := hit
    change 1 ≤ 8*t*u ∧ 8*t*u ≤ 2 at hx
    change 7/16 ≤ 1/4+u*(1/2+t/8) ∧ _ at hz
    rcases ht with rfl | h
    · linarith only [hx.1]
    · obtain rfl := Set.mem_singleton_iff.mp h
      linarith only [hx.2,hz.1]
  · intro t ht
    let u := 2/(4+t)
    have den : 0 < 4+t := by linarith only [ht.1]
    refine ⟨u,⟨div_pos (by norm_num) den,(div_lt_one den).mpr (by linarith only [ht.1])⟩,?_,?_⟩
    · rw [point]
    · intro F left right center
      have height : 1/4+u*(1/2+t/8) = 1/2 := by dsimp only [u]; field_simp; ring
      have horiz : 8*t*u = (16*t)/(4+t) := by dsimp only [u]; ring
      rw [point,height]
      change 8*t*u ∈ Icc F.left F.right ∧ (1/2:ℝ) ∈ Icc F.bottom F.top
      rw [left,right,horiz]
      refine ⟨⟨(le_div_iff₀ den).mpr ?_,(div_le_iff₀ den).mpr ?_⟩,?_⟩
      · linarith only [ht.1]
      · linarith only [ht.2]
      · rw [← center]
        constructor <;> linarith only [F.height_pos]

end SweepEdge

end Turaev94.RibbonGraphs
