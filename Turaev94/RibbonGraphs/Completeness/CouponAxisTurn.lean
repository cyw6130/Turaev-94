/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponBall
public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation
public import Turaev94.RibbonGraphs.Completeness.CouponBelt
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Changing the axis of a localized coupon turn

Conjugate the rotation about the vertical axis by a quarter turn about the
horizontal axis. At every stage the terminal map of an integral turn fixes the
entire inner ball. This compares the spatial belt turn and the turn in the
picture plane by an isotopy fixing the coupon, its bases and everything
outside the outer ball, as in Figure I.4.17. A second isotopy puts the radial
rotation on a common height profile for all bands inside a vertical cylinder.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open Set Real
open scoped ContDiff

noncomputable section

private def xy (a : ℝ) (v : FrameSpace) : FrameSpace := WithLp.toLp 2
  ![v 0 * cos a - v 1 * sin a, v 0 * sin a + v 1 * cos a, v 2]

private theorem xy_inverse (a : ℝ) (v : FrameSpace) : xy (-a) (xy a v) = v := by
  have h := sin_sq_add_cos_sq a
  ext j
  fin_cases j
  · change (_ * cos (-a) - _ * sin (-a)) = v 0
    simp [xy, cos_neg, sin_neg]
    linear_combination (v 0) * h
  · change (_ * sin (-a) + _ * cos (-a)) = v 1
    simp [xy, cos_neg, sin_neg]
    linear_combination (v 1) * h
  · rfl

private def rot (a : ℝ) : FrameSpace ≃ₗᵢ[ℝ] FrameSpace where
  toFun := xy a
  invFun := xy (-a)
  left_inv := xy_inverse a
  right_inv v := by simpa only [neg_neg] using xy_inverse (-a) v
  map_add' u v := by ext i; fin_cases i <;> simp [xy] <;> ring
  map_smul' s v := by ext i; fin_cases i <;> simp [xy] <;> ring
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (_ * cos a - _ * sin a)^2 + (_ * sin a + _ * cos a)^2 + (v 2)^2 = _
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * sin_sq_add_cos_sq a

private theorem smooth_xy : ContDiff ℝ ∞ (fun q : ℝ × FrameSpace ↦ xy q.1 q.2) := by
  let e (j : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
    (contDiff_snd (E := ℝ) (F := FrameSpace) (n := (∞ : WithTop ℕ∞)))
  apply (contDiff_piLp 2).mpr
  intro j
  fin_cases j
  · exact ((e 0).mul (Real.contDiff_cos.comp contDiff_fst)).sub ((e 1).mul (Real.contDiff_sin.comp contDiff_fst))
  · exact ((e 0).mul (Real.contDiff_sin.comp contDiff_fst)).add ((e 1).mul (Real.contDiff_cos.comp contDiff_fst))
  · exact e 2

private def cycle : FrameSpace ≃ₗᵢ[ℝ] FrameSpace :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)

private def tilt (b : ℝ) : FrameSpace ≃ₗᵢ[ℝ] FrameSpace :=
  (cycle.symm.trans (rot b)).trans cycle

private def axisRotation (b a : ℝ) : FrameSpace ≃ₗᵢ[ℝ] FrameSpace :=
  ((tilt b).symm.trans (rot a)).trans (tilt b)

private theorem smooth_tilt : ContDiff ℝ ∞ (fun q : ℝ × FrameSpace ↦ tilt q.1 q.2) :=
  cycle.toContinuousLinearEquiv.contDiff.comp
    (smooth_xy.comp (contDiff_fst.prodMk (cycle.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)))

private theorem smooth_rot_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} {v : E → FrameSpace} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ rot (a x) (v x)) := smooth_xy.comp (ha.prodMk hv)

private theorem smooth_tilt_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} {v : E → FrameSpace} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ tilt (a x) (v x)) := by
  apply ContDiff.comp (g := fun q : ℝ × FrameSpace ↦ tilt q.1 q.2) (f := fun x ↦ (a x,v x)) smooth_tilt
  exact ha.prodMk hv

private theorem smooth_axis_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b a : E → ℝ} {v : E → FrameSpace} (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ axisRotation (b x) (a x) (v x)) := by
  change ContDiff ℝ ∞ (fun x ↦ tilt (b x) (rot (a x) (tilt (-b x) (v x))))
  apply smooth_tilt_apply (v := fun x ↦ rot (a x) (tilt (-b x) (v x))) hb
  apply smooth_rot_apply (v := fun x ↦ tilt (-b x) (v x)) ha
  exact smooth_tilt_apply (a := fun x ↦ -b x) (v := v) hb.neg hv

private theorem rot_zero : rot 0 = 1 := by
  ext v j
  fin_cases j <;> simp [rot, xy]

private theorem rot_turn (n : ℤ) : rot (n * (2 * π)) = 1 := by
  have hs : sin (n * (2 * π)) = 0 := by simpa only [sub_zero, sin_zero, neg_zero] using sin_int_mul_two_pi_sub 0 n
  ext v j
  fin_cases j <;> simp [rot, xy, hs]

private theorem axis_id (b a : ℝ) (h : rot a = 1) : axisRotation b a = 1 := by
  ext1 v
  change tilt b (rot a ((tilt b).symm v)) = v
  rw [h]
  exact (tilt b).apply_symm_apply v

private theorem vertical (a : ℝ) (v : FrameSpace) : axisRotation 0 a v = xy a v := by
  have h : tilt 0 = 1 := by ext1 w; change cycle (rot 0 (cycle.symm w)) = w; rw [rot_zero]; exact cycle.apply_symm_apply w
  change tilt 0 (rot a ((tilt 0).symm v)) = _
  rw [h]; rfl

private theorem planar (a : ℝ) (v : FrameSpace) : axisRotation (π/2) a v =
    WithLp.toLp 2 ![v 0 * cos a - v 2 * sin a, v 1, v 0 * sin a + v 2 * cos a] := by
  have act (b : ℝ) (w : FrameSpace) : tilt b w =
      WithLp.toLp 2 ![w 0, w 1 * cos b - w 2 * sin b, w 1 * sin b + w 2 * cos b] := by
    ext j; fin_cases j <;> rfl
  change tilt (π/2) (xy a (tilt (-(π/2)) v)) = _
  rw [act, act]
  ext j
  fin_cases j <;> simp [xy, sin_pi_div_two, cos_pi_div_two]

/-- Compare the two localized full turns of either sign (or any integral
winding). The comparison fixes every point of the inner ball at all times.
The endpoint formula is on the entire slab, including all incident ribbons. -/
theorem exists_isotopy_vertical_turn_to_planar (n : ℤ) (c : FrameSpace) {r : ℝ}
    (hr : 0 < r) (hc : c 2 ∈ Icc r (1-r)) :
    let θ (p : Space) := n * (2 * π) * cutoff r (coordinates p - c)
    let belt (p : Space) := let v := coordinates p - c
      ambientPoint (c + WithLp.toLp 2 ![v 0 * cos (θ p) - v 1 * sin (θ p),
        v 0 * sin (θ p) + v 1 * cos (θ p), v 2])
    let plane (p : Space) := let v := coordinates p - c
      ambientPoint (c + WithLp.toLp 2 ![v 0 * cos (θ p) - v 2 * sin (θ p),
        v 1, v 0 * sin (θ p) + v 2 * cos (θ p)])
    ∃ J : AmbientIsotopy, (∀ p, J.endpoint (belt p) = plane p) ∧
      ∀ t p, ‖coordinates p - c‖ ≤ r/2 ∨ r ≤ ‖coordinates p - c‖ → J.forward (t,p) = p := by
  intro θ belt plane
  let phase (s : ℝ) := n * (2 * π) * s
  let angle (t : ℝ) := (π/2)*t
  let A (q : ℝ × ℝ) := ((rot (phase q.1)).symm).trans (axisRotation (angle q.2) (phase q.1))
  have hphase : ContDiff ℝ ∞ phase := contDiff_const.mul contDiff_id
  have hβ : ContDiff ℝ ∞ angle := contDiff_const.mul contDiff_id
  have smooth (x : (ℝ × ℝ) × FrameSpace) (_ : x.1.1 ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ A y.1 y.2) x ∧
      ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ (A y.1).symm y.2) x := by
    have w : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ phase y.1.1) := hphase.comp contDiff_fst.fst
    have b : ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ angle y.1.2) := hβ.comp contDiff_fst.snd
    exact ⟨(smooth_axis_apply b w (smooth_rot_apply w.neg contDiff_snd)).contDiffAt,
      (smooth_rot_apply w (smooth_axis_apply b w.neg contDiff_snd)).contDiffAt⟩
  have both {s : ℝ} (h : rot (phase s) = 1) (t : ℝ) : A (s,t) = 1 := by
    simp [A, axis_id _ _ h, h]; rfl
  have out (t : ℝ) : A (0,t) = 1 := both (by simpa [phase] using rot_zero) t
  have inn (t : ℝ) : A (1,t) = 1 := both (by simpa [phase] using rot_turn n) t
  have start (s : ℝ) : A (s,0) = 1 := by
    ext1 v
    change axisRotation (angle 0) (phase s) ((rot (phase s)).symm v) = v
    rw [show angle 0 = 0 by simp [angle], vertical]
    exact (rot (phase s)).apply_symm_apply v
  obtain ⟨J, hJ⟩ := exists_localizedRotation A smooth out start (fun _ ↦ c) contDiff_const hr (fun _ _ ↦ hc)
  have inj : Function.Injective coordinates := fun _ _ e ↦ congrArg ambientPoint e
  refine ⟨J, ?_, ?_⟩
  · intro p
    let v := coordinates p - c
    have disp : coordinates (belt p) - c = rot (θ p) v := by
      dsimp only [belt]; rw [coordinates_ambientPoint, add_sub_cancel_left]; rfl
    have rad : cutoff r (coordinates (belt p) - c) = cutoff r v := by
      rw [disp, cutoff, cutoff, LinearIsometryEquiv.norm_map]
    apply inj
    change coordinates (J.forward (1,belt p)) = coordinates (ambientPoint _)
    rw [hJ, rad, disp]
    conv_rhs => rw [coordinates_ambientPoint]
    change c + axisRotation ((π/2)*1) (θ p) ((rot (θ p)).symm (rot (θ p) v)) = _
    rw [mul_one, LinearIsometryEquiv.symm_apply_apply, planar]
  · intro t p hp
    apply inj
    rw [hJ]
    rcases hp with h | h
    · rw [cutoff_inner hr h, inn]; simp
    · rw [cutoff_outer hr h, out]; simp

open CategoryTheory

/-- Carry the two localized models of a coupon turn onto an arbitrary colored surface.
Both models fix the entire coupon at the endpoint. The formula on every band chart
includes its attachment intervals and the parts passing through the shell. -/
theorem exists_localized_belt_surfaces {C : Type*} [Category* C]
    [CategoryTheory.MonoidalCategory C] [CategoryTheory.RightRigidCategory C]
    {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t) (q : Fin G.surface.coupons)
    (n : ℤ) (c : FrameSpace) {r : ℝ} (hr : 0 < r) (hc : r < c 2 ∧ c 2 < 1-r)
    (localized : ∀ p ∈ (G.surface.coupon q).support, ‖coordinates p-c‖ ≤ r/2) :
    let θ (p : Space) := n * (2 * π) * cutoff r (coordinates p - c)
    let belt (p : Space) := let v := coordinates p - c
      ambientPoint (c + WithLp.toLp 2 ![v 0 * cos (θ p) - v 1 * sin (θ p),
        v 0 * sin (θ p) + v 1 * cos (θ p), v 2])
    let plane (p : Space) := let v := coordinates p - c
      ambientPoint (c + WithLp.toLp 2 ![v 0 * cos (θ p) - v 2 * sin (θ p),
        v 1, v 0 * sin (θ p) + v 2 * cos (θ p)])
    ∃ (I K : AmbientIsotopy) (hI : I.Collared) (hK : K.Collared),
      let B := I.mapColoredSurface G hI
      let P := K.mapColoredSurface B hK
      Nonempty (ColoredMatching I G B) ∧ Nonempty (ColoredMatching K B P) ∧
        (∀ b x, (B.surface.band b).param x = belt ((G.surface.band b).param x) ∧
          (P.surface.band b).param x = plane ((G.surface.band b).param x)) ∧
        ∀ x ∈ unitSquare, (B.surface.coupon q).param x = (G.surface.coupon q).param x ∧
          (P.surface.coupon q).param x = (G.surface.coupon q).param x := by
  intro θ belt plane
  let a (x : ℝ × ℝ) := (n * (2*π) * x.1) * x.2
  let A (x : ℝ × ℝ) := rot (a x)
  have smooth : ContDiff ℝ ∞ a := (contDiff_const.mul contDiff_fst).mul contDiff_snd
  have smoothA (x : (ℝ × ℝ) × FrameSpace) (_ : x.1.1 ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ A y.1 y.2) x ∧
      ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ (A y.1).symm y.2) x :=
    ⟨(smooth_rot_apply (smooth.comp contDiff_fst) contDiff_snd).contDiffAt,
      (smooth_rot_apply (smooth.comp contDiff_fst).neg contDiff_snd).contDiffAt⟩
  have zero (t : ℝ) : A (0,t) = 1 := by simp only [A,a,mul_zero,zero_mul,rot_zero]
  have start (u : ℝ) : A (u,0) = 1 := by simp only [A,a,mul_zero,rot_zero]
  have wall : c 2 ∈ Icc r (1-r) := ⟨hc.1.le,hc.2.le⟩
  obtain ⟨I,act⟩ := exists_localizedRotation A smoothA zero start (fun _ ↦ c) contDiff_const hr (fun _ _ ↦ wall)
  obtain ⟨K,turn,fixed⟩ := exists_isotopy_vertical_turn_to_planar n c hr wall
  have endI (p : Space) : I.endpoint p = belt p := by
    have e := act 1 p
    simp only [A,a,mul_one] at e
    exact congrArg ambientPoint e
  have axis (p : Space) (h : ‖coordinates p-c‖ ≤ r/2) : I.endpoint p = p := by
    have e := act 1 p
    simp only [cutoff_inner hr h,A,a,mul_one,rot_turn,LinearIsometryEquiv.coe_one,id_eq,add_sub_cancel] at e
    exact congrArg ambientPoint e
  have collared (J : AmbientIsotopy) (out : ∀ p, r ≤ ‖coordinates p-c‖ → J.endpoint p = p) : J.Collared := by
    refine ⟨min (c 2-r) (1-(c 2+r)), lt_min (sub_pos.mpr hc.1) (by linarith only [hc.2]), ?_⟩
    intro p hp
    apply out
    obtain ⟨lo,hi⟩ := abs_le.mp (show |p.2.2-c 2| ≤ ‖coordinates p-c‖ from PiLp.norm_apply_le (coordinates p-c) 2)
    rcases hp with h | h
    · linarith only [lo,h,min_le_left (c 2-r) (1-(c 2+r))]
    · linarith only [hi,h,min_le_right (c 2-r) (1-(c 2+r))]
  have hI : I.Collared := collared I fun p h ↦ by
    have e := act 1 p
    simp only [cutoff_outer hr h,zero,LinearIsometryEquiv.coe_one,id_eq,add_sub_cancel] at e
    exact congrArg ambientPoint e
  have hK := collared K (fun p h ↦ fixed 1 p (Or.inr h))
  refine ⟨I,K,hI,hK,⟨I.matching_mapColoredSurface G hI⟩, ⟨K.matching_mapColoredSurface _ hK⟩, ?_, ?_⟩
  · intro b x
    let p := (G.surface.band b).param x
    exact ⟨endI p,(congrArg K.endpoint (endI p)).trans (turn p)⟩
  · intro x hx
    let p := (G.surface.coupon q).param x
    have small := localized p ⟨x,hx,rfl⟩
    exact ⟨axis p small,(congrArg K.endpoint (axis p small)).trans (fixed 1 p (Or.inl small))⟩

/-- Squared distance of a displacement from the vertical rotation axis. -/
def horizontalRadiusSq (v : FrameSpace) : ℝ := ‖v‖^2 - (v 2)^2

private theorem rot_add_apply (a b : ℝ) (v : FrameSpace) :
    rot a (rot b v) = rot (a+b) v := by
  ext i
  fin_cases i <;> simp [rot,xy,cos_add,sin_add] <;> ring

private theorem height_belt_plateau (n : ℤ) {u : ℝ} (hu : u ∈ Icc (1/4:ℝ) (3/4)) :
    CouponBelt.beltAngle n u = n*(2*π) := by
  unfold CouponBelt.beltAngle Twist.angle
  rw [crossingTime_top (by linarith only [hu.1]),crossingTime_bottom (by linarith only [hu.2]),
    mul_one,mul_zero,add_zero]

/-- Straighten the radial turn of `exists_localized_belt_surfaces` onto the common
angle of `CouponBelt` on the entire inner cylinder. The comparison fixes the coupon ball
throughout and is supported in the cylinder of radius and half-height `r`. -/
theorem exists_isotopy_shell_to_height_belt (n : ℤ) (c : FrameSpace) {r : ℝ}
    (hr : 0 < r) (hc : r < c 2 ∧ c 2 < 1-r) :
    let turn (p : Space) (θ : ℝ) := let v := coordinates p - c
      ambientPoint (c + WithLp.toLp 2 ![v 0 * cos θ - v 1 * sin θ, v 0 * sin θ + v 1 * cos θ, v 2])
    ∃ J : AmbientIsotopy, J.Collared ∧
      (∀ t p, let v := coordinates p - c
        ‖v‖ ≤ r/2 ∨ r^2 ≤ horizontalRadiusSq v ∨ r ≤ |v 2| → J.forward (t,p) = p) ∧
      ∀ p, let v := coordinates p-c
        horizontalRadiusSq v ≤ (r/2)^2 →
          J.endpoint (turn p (n*(2*π)*cutoff r v)) =
            turn p (CouponBelt.beltAngle n ((v 2/r+1)/2)) := by
  intro turn
  let radial (v : FrameSpace) := n*(2*π)*cutoff r v
  let width (v : FrameSpace) := Real.smoothTransition ((r^2-horizontalRadiusSq v)/(r^2-(r/2)^2))
  let belt (v : FrameSpace) := CouponBelt.beltAngle n ((v 2/r+1)/2)
  let phase (v : FrameSpace) := width v * belt v - radial v
  have height := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff (n := (∞ : WithTop ℕ∞))
  have hρ : ContDiff ℝ ∞ horizontalRadiusSq := (contDiff_id.norm_sq ℝ).sub (height.pow 2)
  have hw : ContDiff ℝ ∞ width := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub hρ).div_const _)
  have hb : ContDiff ℝ ∞ belt := (CouponBelt.contDiff_beltAngle n).comp
    (((height.div_const r).add contDiff_const).div_const _)
  have hs : ContDiff ℝ ∞ phase := (hw.mul hb).sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)))
  have hden : 0 < r^2-(r/2)^2 := by nlinarith only [sq_pos_of_pos hr]
  have inner {v : FrameSpace} (h : horizontalRadiusSq v ≤ (r/2)^2) : width v = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith only [h]))
  have outside {v : FrameSpace} (h : r^2 ≤ horizontalRadiusSq v) : width v = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hden.le)
  have hphase (a : ℝ) (v : FrameSpace) : phase (rot a v) = phase v := by
    have hz : (rot a v) 2 = v 2 := rfl
    simp only [phase,width,belt,radial,cutoff,horizontalRadiusSq,LinearIsometryEquiv.norm_map,hz]
  let act (t : ℝ) (p : Space) := let v := coordinates p - c
    ambientPoint (c + rot (t * phase v) v)
  have action (t : ℝ) (p : Space) : coordinates (act t p) - c =
      rot (t * phase (coordinates p - c)) (coordinates p - c) := by
    dsimp only [act]
    rw [coordinates_ambientPoint, add_sub_cancel_left]
  have smooth {f : ℝ × Space → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun q : ℝ × Space ↦ act (f q) q.2) := by
    have disp := (contDiff_coordinates.comp (contDiff_snd (E := ℝ))).sub
      (contDiff_const (c := c) (n := (∞ : WithTop ℕ∞)))
    exact contDiff_ambientPoint.comp (contDiff_const.add
      (smooth_rot_apply (hf.mul (hs.comp disp)) disp))
  have idact {p : Space} {t : ℝ} (h : t * phase (coordinates p-c) = 0) : act t p = p := by
    simp only [act,h,rot_zero,LinearIsometryEquiv.coe_one,id_eq,add_sub_cancel,ambientPoint_coordinates]
  have inv (t : ℝ) (p : Space) : act (-t) (act t p) = p := by
    change ambientPoint (c + rot _ (coordinates (act t p)-c)) = _
    rw [action,hphase,rot_add_apply,neg_mul,neg_add_cancel,rot_zero]
    simp only [LinearIsometryEquiv.coe_one,id_eq,add_sub_cancel,ambientPoint_coordinates]
  have hz (t : ℝ) (p : Space) : (act t p).2.2 = p.2.2 := by
    change c 2 + (p.2.2-c 2) = _
    abel
  have local_eq (t : ℝ) (p : Space) (h : let v := coordinates p - c
      ‖v‖ ≤ r/2 ∨ r^2 ≤ horizontalRadiusSq v ∨ r ≤ |v 2|) : act t p = p := by
    let v := coordinates p - c
    have zbound : |v 2| ≤ ‖v‖ := PiLp.norm_apply_le v 2
    apply idact
    suffices e : phase v = 0 by rw [show coordinates p-c = v from rfl,e,mul_zero]
    rcases h with ball | side | cap
    · change ‖v‖ ≤ r/2 at ball
      have inside : horizontalRadiusSq v ≤ (r/2)^2 := by
        unfold horizontalRadiusSq
        nlinarith only [sq_le_sq' (by linarith only [norm_nonneg v,hr] : -(r/2) ≤ ‖v‖) ball,
          sq_nonneg (v 2)]
      have mid : (v 2 / r + 1) / 2 ∈ Icc (1/4:ℝ) (3/4) := by
        have bounds := abs_le.mp (zbound.trans ball)
        constructor
        · linarith only [(le_div_iff₀ hr).mpr (show (-1/2)*r ≤ v 2 by linarith only [bounds.1])]
        · linarith only [(div_le_iff₀ hr).mpr (show v 2 ≤ (1/2)*r by linarith only [bounds.2])]
      simp only [phase,belt,radial,inner inside,one_mul,height_belt_plateau n mid,cutoff_inner hr ball,
        mul_one,sub_self]
    · change r^2 ≤ horizontalRadiusSq v at side
      have big : r ≤ ‖v‖ := by
        unfold horizontalRadiusSq at side
        nlinarith only [side,sq_nonneg (v 2),norm_nonneg v,hr]
      simp only [phase,outside side,zero_mul,radial,cutoff_outer hr big,mul_zero,sub_self]
    · change r ≤ |v 2| at cap
      have wall : (v 2/r+1)/2 ≤ 1/12 ∨ 1-1/12 ≤ (v 2/r+1)/2 := by
        rcases le_abs.mp cap with lo | hi
        · right
          linarith only [(one_le_div hr).mpr lo]
        · left
          linarith only [(div_le_iff₀ hr).mpr (show v 2 ≤ (-1)*r by linarith only [hi])]
      simp only [phase,belt,CouponBelt.beltAngle_collar n wall,mul_zero,radial,
        cutoff_outer hr (cap.trans zbound),sub_self]
  let J : AmbientIsotopy := {
    forward q := act q.1 q.2
    backward q := act (-q.1) q.2
    smooth := smooth contDiff_fst
    smooth_inv := smooth contDiff_fst.neg
    maps_slab t _ p hp := by simpa only [slab, mem_ofPred_eq, hz] using hp
    inv_maps_slab t _ p hp := by simpa only [slab, mem_ofPred_eq, hz] using hp
    left_inv t _ p _ := inv t p
    right_inv t _ p _ := by simpa only [neg_neg] using inv (-t) p
    start p _ := idact (zero_mul _)
    fixed t _ p hp := local_eq t p (Or.inr (Or.inr (by
      change r ≤ |p.2.2-c 2|
      rcases hp with h | h
      · exact le_abs.mpr (.inr (by linarith only [h,hc.1]))
      · exact le_abs.mpr (.inl (by linarith only [h,hc.2]))))) }
  have collared : J.Collared := by
    refine ⟨min (c 2-r) (1-(c 2+r)),lt_min (sub_pos.mpr hc.1) (by linarith only [hc.2]),?_⟩
    intro p hp
    apply local_eq 1 p (Or.inr (Or.inr ?_))
    change r ≤ |p.2.2-c 2|
    rcases hp with h | h
    · exact le_abs.mpr (.inr (by linarith only [h,min_le_left (c 2-r) (1-(c 2+r))]))
    · exact le_abs.mpr (.inl (by linarith only [h,min_le_right (c 2-r) (1-(c 2+r))]))
  refine ⟨J,collared,local_eq,?_⟩
  intro p v h
  have disp : coordinates (turn p (radial v)) - c = rot (radial v) v := by
    dsimp only [turn]
    rw [coordinates_ambientPoint, add_sub_cancel_left]
    rfl
  change ambientPoint (c + rot (1 * phase _) (coordinates (turn p (radial v))-c)) =
    ambientPoint (c + rot (belt v) v)
  rw [disp,one_mul,hphase,rot_add_apply]
  simp only [phase, inner h, one_mul, sub_add_cancel]

/-- On actual band charts the localized turn agrees, after a collared deformation, with
the height-dependent belt on the inner cylinder. The coupon and all its attachments are
fixed at the endpoint, including when the incident bands have different radii. -/
theorem exists_height_belt_surface {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)
    (q : Fin G.surface.coupons) (n : ℤ) (c : FrameSpace) {r : ℝ} (hr : 0 < r)
    (hc : r < c 2 ∧ c 2 < 1-r)
    (localized : ∀ p ∈ (G.surface.coupon q).support, ‖coordinates p-c‖ ≤ r/2) :
    ∃ (I J : AmbientIsotopy) (hI : I.Collared) (hJ : J.Collared),
      let B := I.mapColoredSurface G hI
      let H := J.mapColoredSurface B hJ
      Nonempty (ColoredMatching I G B) ∧ Nonempty (ColoredMatching J B H) ∧
      (∀ b x, let v := coordinates ((G.surface.band b).param x) - c
        let θ := CouponBelt.beltAngle n ((v 2/r+1)/2)
        horizontalRadiusSq v ≤ (r/2)^2 →
          (H.surface.band b).param x =
            ambientPoint (c + WithLp.toLp 2 ![v 0*cos θ-v 1*sin θ,v 0*sin θ+v 1*cos θ,v 2])) ∧
      ∀ x ∈ unitSquare, (H.surface.coupon q).param x = (G.surface.coupon q).param x := by
  obtain ⟨I,_,hI,_,matchI,_,charts,coupon⟩ :=
    exists_localized_belt_surfaces G q n c hr hc localized
  obtain ⟨J,hJ,fixed,profile⟩ := exists_isotopy_shell_to_height_belt n c hr hc
  refine ⟨I,J,hI,hJ,matchI,⟨J.matching_mapColoredSurface _ hJ⟩,?_,?_⟩
  · intro b x v θ h
    change J.endpoint (((I.mapColoredSurface G hI).surface.band b).param x) = _
    rw [(charts b x).1]
    exact profile _ h
  · intro x hx
    change J.endpoint (((I.mapColoredSurface G hI).surface.coupon q).param x) = _
    rw [(coupon x hx).1]
    exact fixed 1 _ (Or.inl (localized _ ⟨x,hx,rfl⟩))

end

end Turaev94.RibbonGraphs.CouponFrame
