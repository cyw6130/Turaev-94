/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponRotations
public import Turaev94.RibbonGraphs.Isotopy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Straightening a moving normal by a slab isotopy

Localize the rotation of a unit normal to a ball about a moving center.
Use a cutoff in the squared Euclidean radius to select a rotation from the
deformation. Each sphere about the center is invariant, so taking the inverse
rotation at the same radius gives a smooth inverse. On the inner ball the
entire patch undergoes a rigid motion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- The Euclidean metric coordinates of an ambient point, in the order `(x,y,z)`. -/
def coordinates (p : Space) : FrameSpace := WithLp.toLp 2 ![p.1, p.2.1, p.2.2]

/-- Write a Euclidean position in the slab's product coordinates. -/
def ambientPoint (v : FrameSpace) : Space := (v 0, v 1, v 2)

theorem coordinates_ambientPoint (v : FrameSpace) : coordinates (ambientPoint v) = v := by
  ext i
  fin_cases i <;> rfl

theorem ambientPoint_coordinates (p : Space) : ambientPoint (coordinates p) = p := rfl

theorem contDiff_coordinates : ContDiff ℝ ∞ coordinates := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd

theorem contDiff_ambientPoint : ContDiff ℝ ∞ ambientPoint :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

/-- The radial rotation parameter, one on the inner half-ball and zero outside the ball. -/
def cutoff (r : ℝ) (v : FrameSpace) : ℝ :=
  Real.smoothTransition ((r ^ 2 - ‖v‖ ^ 2) / (r ^ 2 - (r / 2) ^ 2))

private theorem contDiff_cutoff (r : ℝ) : ContDiff ℝ ∞ (cutoff r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)

theorem cutoff_inner {r : ℝ} (hr : 0 < r) {v : FrameSpace} (h : ‖v‖ ≤ r / 2) :
    cutoff r v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (one_le_div (by nlinarith only [sq_pos_of_pos hr] : 0 < r ^ 2 - (r / 2) ^ 2)).mpr
  linarith only [sq_le_sq' (by linarith only [norm_nonneg v, hr] : -(r / 2) ≤ ‖v‖) h]

theorem cutoff_outer {r : ℝ} (hr : 0 < r) {v : FrameSpace} (h : r ≤ ‖v‖) :
    cutoff r v = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by gcongr))
    (by nlinarith only [sq_nonneg r])

private def radialAction (A : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace) (c : ℝ → FrameSpace) (r : ℝ) (q : ℝ × Space) : Space :=
  let v := coordinates q.2 - c q.1
  ambientPoint (c q.1 + A (cutoff r v, q.1) v)

private theorem displacement (A : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace) (c : ℝ → FrameSpace) (r t : ℝ) (p : Space) :
    coordinates (radialAction A c r (t,p)) - c t =
      A (cutoff r (coordinates p - c t), t) (coordinates p - c t) := by
  rw [radialAction, coordinates_ambientPoint, add_sub_cancel_left]

private theorem contDiff_radialAction {A : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace}
    (hA : ∀ x : (ℝ × ℝ) × FrameSpace, x.1.1 ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ A y.1 y.2) x)
    {c : ℝ → FrameSpace} (hc : ContDiff ℝ ∞ c) (r : ℝ) : ContDiff ℝ ∞ (radialAction A c r) := by
  let v (q : ℝ × Space) := coordinates q.2 - c q.1
  have hv : ContDiff ℝ ∞ v := (contDiff_coordinates.comp contDiff_snd).sub (hc.comp contDiff_fst)
  apply contDiff_iff_contDiffAt.mpr
  intro q
  have h := hA ((cutoff r (v q), q.1), v q) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have compose := h.comp q ((((contDiff_cutoff r).comp hv).prodMk contDiff_fst).prodMk hv).contDiffAt
  exact contDiff_ambientPoint.contDiffAt.comp q ((hc.comp contDiff_fst).contDiffAt.add compose)

private theorem radial_inverse (A : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace) (c : ℝ → FrameSpace) (r t : ℝ) (p : Space) :
    radialAction (fun x ↦ (A x).symm) c r (t, radialAction A c r (t,p)) = p := by
  let v := coordinates p - c t
  let B := A (cutoff r v, t)
  have disp : coordinates (radialAction A c r (t,p)) - c t = B v := displacement ..
  have radius : cutoff r (B v) = cutoff r v := by rw [cutoff, cutoff, B.norm_map]
  change ambientPoint (c t + (A (_, t)).symm (coordinates (radialAction A c r (t,p)) - c t)) = p
  rw [disp, radius, show (A (cutoff r v, t)).symm (B v) = v from B.symm_apply_apply _]
  simp [v, ambientPoint_coordinates]

private theorem radial_outside {A : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace} (zero : ∀ t, A (0,t) = 1)
    (c : ℝ → FrameSpace) {r : ℝ} (hr : 0 < r) {t : ℝ} {p : Space} (h : r ≤ ‖coordinates p - c t‖) :
    radialAction A c r (t,p) = p := by
  simp [radialAction, cutoff_outer hr h, zero, ambientPoint_coordinates]

private theorem height_bound (c : ℝ → FrameSpace) (t : ℝ) (p : Space) :
    |p.2.2 - c t 2| ≤ ‖coordinates p - c t‖ :=
  PiLp.norm_apply_le (coordinates p - c t) 2

private theorem radial_maps_slab {A : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace} (zero : ∀ t, A (0,t) = 1)
    (c : ℝ → FrameSpace) {r : ℝ} (hr : 0 < r) {t : ℝ} (lo : r ≤ c t 2) (hi : c t 2 ≤ 1-r) :
    MapsTo (fun p ↦ radialAction A c r (t,p)) slab slab := by
  intro p hp
  change radialAction A c r (t,p) ∈ slab
  by_cases h : r ≤ ‖coordinates p - c t‖
  · rwa [radial_outside zero c hr h]
  · let p' := radialAction A c r (t,p)
    have b := height_bound c t p'
    rw [show coordinates p' - c t = _ from displacement A c r t p, LinearIsometryEquiv.norm_map] at b
    exact ⟨by linarith only [(abs_le.mp b).1, lo, lt_of_not_ge h],
      by linarith only [(abs_le.mp b).2, hi, lt_of_not_ge h]⟩

/-- Apply a smooth family of rotations on concentric spheres inside a moving ball.
The first rotation parameter is one on the inner ball and zero outside the outer
ball. The second parameter is time. -/
theorem exists_localizedRotation (A : ℝ × ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace)
    (smooth : ∀ x : (ℝ × ℝ) × FrameSpace, x.1.1 ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ A y.1 y.2) x ∧
      ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × FrameSpace ↦ (A y.1).symm y.2) x)
    (zero : ∀ t, A (0,t) = 1) (start : ∀ s, A (s,0) = 1)
    (c : ℝ → FrameSpace) (hc : ContDiff ℝ ∞ c) {r : ℝ} (hr : 0 < r)
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, c t 2 ∈ Icc r (1-r)) :
    ∃ J : AmbientIsotopy, ∀ t p, coordinates (J.forward (t,p)) =
      c t + A (cutoff r (coordinates p - c t),t) (coordinates p - c t) := by
  let inv (x : ℝ × ℝ) := (A x).symm
  have inv_zero (t : ℝ) : inv (0,t) = 1 := by change (A (0,t)).symm = 1; rw [zero]; rfl
  let J : AmbientIsotopy :=
    { forward := radialAction A c r
      backward := radialAction inv c r
      smooth := contDiff_radialAction (fun x hx ↦ (smooth x hx).1) hc r
      smooth_inv := contDiff_radialAction (fun x hx ↦ (smooth x hx).2) hc r
      maps_slab := fun t ht ↦ radial_maps_slab zero c hr (inside t ht).1 (inside t ht).2
      inv_maps_slab := fun t ht ↦ radial_maps_slab inv_zero c hr (inside t ht).1 (inside t ht).2
      left_inv := fun t _ p _ ↦ radial_inverse A c r t p
      right_inv := fun t _ p _ ↦ radial_inverse inv c r t p
      start := fun p _ ↦ by simp [radialAction, start, ambientPoint_coordinates]
      fixed := fun t ht p hp ↦ by
        apply radial_outside zero c hr
        obtain ⟨lo, hi⟩ := inside t ht
        have b := height_bound c t p
        rcases hp with h | h
        · linarith only [(abs_le.mp b).1, lo, h]
        · linarith only [(abs_le.mp b).2, hi, h] }

  exact ⟨J, fun _ _ ↦ coordinates_ambientPoint _⟩

/-- A boundary-fixing ambient isotopy aligning a normal in a moving ball. The rotation
acts on the whole inner ball, including the width of a ribbon or a coupon's bases.
The ambient endpoint is the identity. -/
theorem exists_ambient_normal_alignment (c n : ℝ → FrameSpace) (hc : ContDiff ℝ ∞ c)
    (hn : ContDiff ℝ ∞ n) (unit : ∀ t, ‖n t‖ = 1) (loop : n 1 = n 0)
    {r : ℝ} (hr : 0 < r) (inside : ∀ t ∈ Icc (0 : ℝ) 1, c t 2 ∈ Icc r (1-r)) :
    ∃ (J : AmbientIsotopy) (B : ℝ → FrameSpace ≃ₗᵢ[ℝ] FrameSpace),
      (∀ p, J.endpoint p = p) ∧ (∀ t, B t (n t) = n 0 ∧ (B t).det = 1) ∧
      (∀ t p, ‖coordinates p - c t‖ ≤ r / 2 →
        coordinates (J.forward (t,p)) = c t + B t (coordinates p - c t)) ∧
      ∀ t p, r ≤ ‖coordinates p - c t‖ → J.forward (t,p) = p := by
  obtain ⟨A, smooth, det, zero, still, align⟩ := exists_normal_alignment n hn unit
  obtain ⟨J, action⟩ := exists_localizedRotation A smooth zero (still 0 rfl) c hc hr inside
  have inj : Function.Injective coordinates := fun _ _ h ↦ congrArg ambientPoint h
  refine ⟨J, fun t ↦ A (1,t), ?_, fun t ↦ ⟨align t, det 1 ⟨zero_le_one, le_rfl⟩ t⟩, ?_, ?_⟩
  · intro p
    apply inj
    simpa only [AmbientIsotopy.endpoint, still 1 loop, LinearIsometryEquiv.coe_one, id_eq,
      add_sub_cancel] using action 1 p
  · intro t p hp
    simpa only [cutoff_inner hr hp] using action t p
  · intro t p hp
    apply inj
    simpa only [cutoff_outer hr hp, zero, LinearIsometryEquiv.coe_one, id_eq, add_sub_cancel] using action t p

end

end Turaev94.RibbonGraphs.CouponFrame
