/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition
public import Turaev94.RibbonGraphs.RealizationProofs.CrossingMotion
public import Turaev94.RibbonGraphs.RealizationProofs.TwistCancellation

/-!
# Sliding a full twist through a crossing

The crossing motion exchanges the two intervals by translations. Its
terminal map translates a neighborhood of the right interval rigidly, so
a rotating interval fits through the same motion. Varying the two height
profiles moves the crossing below the twist while fixing both free faces.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TwistSlide

open Set Crossing
open scoped ContDiff

noncomputable section

private def shift (d u y : ℝ) :=
  u * (1-2*(Real.smoothTransition (2*(y/d)-1/2) : ℝ))

private def move (d u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y := p.2 / depthScale u + d * sideMask p.1
  let x := p.1 + shift d u y
  (x,depthScale u * y + depthCorrection d u x)

private def unmove (d u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y := (p.2-depthCorrection d u p.1)/depthScale u
  let x := p.1 - shift d u y
  (x,depthScale u*(y-d*sideMask x))

private theorem unmove_move (d u : ℝ) (p : ℝ × ℝ) : unmove d u (move d u p) = p := by
  simp [move,unmove,(depthScale_pos u).ne']
  field_simp [(depthScale_pos u).ne']

private theorem move_unmove (d u : ℝ) (p : ℝ × ℝ) : move d u (unmove d u p) = p := by
  simp only [move,unmove, mul_div_cancel_left₀ _ (depthScale_pos _).ne', sub_add_cancel]
  field_simp [(depthScale_pos u).ne']
  simp

private theorem smooth_move (d : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ move d p.1 p.2) := by
  unfold move shift depthCorrection sideMask
  have hs : ContDiff ℝ ∞ depthScale := by unfold depthScale lowerSlack upperSlack; fun_prop
  unfold lowerSlack upperSlack
  fun_prop (disch := exact fun _ ↦ (depthScale_pos _).ne')

private theorem smooth_unmove (d : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ unmove d p.1 p.2) := by
  unfold unmove shift depthCorrection sideMask
  have hs : ContDiff ℝ ∞ depthScale := by unfold depthScale lowerSlack upperSlack; fun_prop
  unfold lowerSlack upperSlack
  fun_prop (disch := exact fun _ ↦ (depthScale_pos _).ne')

private theorem move_zero (d : ℝ) (p : ℝ × ℝ) : move d 0 p = p := by
  simp [move,shift,depthScale,depthCorrection,lowerSlack,upperSlack,
    Real.smoothTransition.zero_of_nonpos (show (-7:ℝ) ≤ 0 by norm_num)]

private theorem shift_zero (d u : ℝ) : shift d u 0 = u := by
  unfold shift
  rw [Real.smoothTransition.zero_of_nonpos (by simp),mul_zero,sub_zero,mul_one]

private theorem shift_full {d : ℝ} (hd : d ≠ 0) (u : ℝ) : shift d u d = -u := by
  simp only [shift,div_self hd,mul_one,Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2-1/2)]
  ring

private theorem move_left (d u : ℝ) {x : ℝ} (hx : x ∈ Icc (9/10) (11/10)) :
    move d u (x,0) = (x+u,0) := by
  rw [← motion_left d (u := u) hx]
  have h₀ := sideMask_zero (show x ≤ 5/4 by linarith [hx.2])
  simp [move,motion,h₀,shift_zero,slideX]

private theorem move_right {d : ℝ} (hd : d ≠ 0) (u : ℝ) {x : ℝ} (hx : x ∈ Icc (19/10) (21/10)) :
    move d u (x,0) = (x-u,d*u*(1-u)) := by
  rw [← motion_right hd (u := u) hx]
  have h₀ := sideMask_one (show 7/4 ≤ x by linarith [hx.1])
  norm_num [move,motion,h₀,shift_full hd,slideX,div_self hd,sub_eq_add_neg]

private theorem move_one_right {d x y : ℝ} (hd : d = 1 ∨ d = -1)
    (hx : x ∈ Icc (19/10) (21/10)) (hy : y ∈ Icc (-(1/10)) (1/10)) :
    move d 1 (x,y) = (x-1,y) := by
  have hs : depthScale 1 = 3 := by
    norm_num [depthScale,lowerSlack,upperSlack,
      Real.smoothTransition.zero_of_nonpos (by norm_num : (1:ℝ)-8*1 ≤ 0)]
  have hslide : shift d 1 (y/3+d) = -1 := by
    unfold shift
    rw [Real.smoothTransition.one_of_one_le]
    · norm_num
    · rcases hd with rfl | rfl <;> norm_num <;> linarith [hy.1,hy.2]
  have hl := sideMask_one (show 7/4 ≤ x by linarith [hx.1])
  have hr := sideMask_zero (show x-1 ≤ 5/4 by linarith [hx.2])
  simp only [move,hs,hl,mul_one,hslide,← sub_eq_add_neg,depthCorrection,hr]
  norm_num [lowerSlack,upperSlack]
  ring

/-- Rotation of the right disk. Its angular cutoff depends only on squared distance
to the center, so negating the angle gives its inverse on the entire plane. -/
private def turn (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let r := (p.1-2)^2 + p.2^2
  let φ := θ * Real.smoothTransition (2-4*r)
  (2+(p.1-2)*Real.cos φ - p.2*Real.sin φ, (p.1-2)*Real.sin φ + p.2*Real.cos φ)

private theorem turn_radius (θ : ℝ) (p : ℝ × ℝ) :
    ((turn θ p).1-2)^2 + (turn θ p).2^2 = (p.1-2)^2 + p.2^2 := by
  let φ := θ * Real.smoothTransition (2-4*((p.1-2)^2+p.2^2))
  change (2+(p.1-2)*Real.cos φ-p.2*Real.sin φ-2)^2 +
    ((p.1-2)*Real.sin φ+p.2*Real.cos φ)^2 = _
  linear_combination ((p.1-2)^2+p.2^2) * Real.sin_sq_add_cos_sq φ

private theorem turn_neg (θ : ℝ) (p : ℝ × ℝ) : turn (-θ) (turn θ p) = p := by
  let φ := θ * Real.smoothTransition (2-4*((p.1-2)^2+p.2^2))
  unfold turn
  rw [show (2+(p.1-2)*Real.cos φ-p.2*Real.sin φ-2)^2 +
    ((p.1-2)*Real.sin φ+p.2*Real.cos φ)^2 = _ from turn_radius θ p]
  change (2+((turn θ p).1-2)*Real.cos ((-θ)*_) - (turn θ p).2*Real.sin ((-θ)*_),
    ((turn θ p).1-2)*Real.sin ((-θ)*_) + (turn θ p).2*Real.cos ((-θ)*_)) = p
  simp only [neg_mul,Real.cos_neg,Real.sin_neg]
  apply Prod.ext
  · change 2 + (2+(p.1-2)*Real.cos φ-p.2*Real.sin φ-2)*Real.cos φ -
      ((p.1-2)*Real.sin φ+p.2*Real.cos φ)*(-Real.sin φ) = p.1
    linear_combination (p.1-2)*Real.sin_sq_add_cos_sq φ
  · change (2+(p.1-2)*Real.cos φ-p.2*Real.sin φ-2)*(-Real.sin φ) +
      ((p.1-2)*Real.sin φ+p.2*Real.cos φ)*Real.cos φ = p.2
    linear_combination p.2*Real.sin_sq_add_cos_sq φ

private theorem smooth_turn : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ turn p.1 p.2) := by
  unfold turn; fun_prop

private theorem turn_zero (p : ℝ × ℝ) : turn 0 p = p := by simp [turn]

private theorem turn_left (θ : ℝ) {x : ℝ} (hx : x ∈ Icc (9/10) (11/10)) :
    turn θ (x,0) = (x,0) := by
  have h : 2-4*((x-2)^2+(0:ℝ)^2) ≤ 0 := by nlinarith [hx.2, sq_nonneg (x-11/10)]
  unfold turn
  dsimp only
  rw [Real.smoothTransition.zero_of_nonpos h]
  simp

private theorem turn_right (θ : ℝ) {r : ℝ} (hr : r ∈ Icc (-(1/10)) (1/10)) :
    turn θ (2+r,0) = (2+r*Real.cos θ,r*Real.sin θ) := by
  have h : 1 ≤ 2-4*(r^2+(0:ℝ)^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ r+1/10 by linarith [hr.1])]
  unfold turn
  dsimp only
  rw [add_sub_cancel_left,Real.smoothTransition.one_of_one_le h]
  simp

private def progress (τ z : ℝ) :=
  (1-τ)*crossingTime (2*z-1) + τ*crossingTime (2*z)

private def drawing (d τ : ℝ) (p : Space) : Space :=
  let v := move d (progress τ p.2.2)
    (turn ((2*Real.pi)*progress (1-τ) p.2.2) (p.1,p.2.1))
  (v.1,v.2,p.2.2)

private def inverseDrawing (d τ : ℝ) (p : Space) : Space :=
  let v := turn (-((2*Real.pi)*progress (1-τ) p.2.2))
    (unmove d (progress τ p.2.2) (p.1,p.2.1))
  (v.1,v.2,p.2.2)

private theorem inverse_drawing (d τ : ℝ) (p : Space) :
    inverseDrawing d τ (drawing d τ p) = p := by
  simp only [drawing,inverseDrawing,Prod.mk.eta,unmove_move,turn_neg]

private theorem drawing_inverse (d τ : ℝ) (p : Space) :
    drawing d τ (inverseDrawing d τ p) = p := by
  have h (θ : ℝ) (q) : turn θ (turn (-θ) q) = q := by simpa only [neg_neg] using turn_neg (-θ) q
  simp only [drawing,inverseDrawing,Prod.mk.eta,h,move_unmove]

private theorem smooth_progress : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ progress p.1 p.2) := by
  unfold progress
  have := contDiff_crossingTime
  fun_prop

private theorem smooth_drawing (d : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Space ↦ drawing d p.1 p.2) := by
  let θ (p : ℝ × Space) := (2*Real.pi)*progress (1-p.1) p.2.2.2
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (smooth_progress.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd.snd.snd))
  have hv := (smooth_move d).comp
    ((smooth_progress.comp (contDiff_fst.prodMk contDiff_snd.snd.snd)).prodMk
      (smooth_turn.comp (hθ.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))))
  exact hv.fst.prodMk (hv.snd.prodMk contDiff_snd.snd.snd)

private theorem smooth_inverseDrawing (d : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Space ↦ inverseDrawing d p.1 p.2) := by
  let θ (p : ℝ × Space) := (2*Real.pi)*progress (1-p.1) p.2.2.2
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (smooth_progress.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd.snd.snd))
  have hv := smooth_turn.comp (hθ.neg.prodMk ((smooth_unmove d).comp
    ((smooth_progress.comp (contDiff_fst.prodMk contDiff_snd.snd.snd)).prodMk
      (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))))
  exact hv.fst.prodMk (hv.snd.prodMk contDiff_snd.snd.snd)

private theorem progress_boundary (τ z : ℝ) (h : z = 0 ∨ z = 1) : progress τ z = z := by
  rcases h with rfl | rfl
  · rw [progress,crossingTime_bottom (show 2*0-1 ≤ (1/4:ℝ) by norm_num),
      crossingTime_bottom (show 2*0 ≤ (1/4:ℝ) by norm_num),mul_zero,mul_zero,add_zero]
  · rw [progress,crossingTime_top (show (3/4:ℝ) ≤ 2*1-1 by norm_num),
      crossingTime_top (show (3/4:ℝ) ≤ 2*1 by norm_num),mul_one,mul_one,sub_add_cancel]

/-- A boundary-plane-fixing motion changing the relative heights of the twist and crossing. -/
private def isotopy (d : ℝ) : AmbientIsotopy where
  forward q := drawing d q.1 (inverseDrawing d 0 q.2)
  backward q := drawing d 0 (inverseDrawing d q.1 q.2)
  smooth := (smooth_drawing d).comp (contDiff_fst.prodMk ((smooth_inverseDrawing d).comp
    (contDiff_const.prodMk contDiff_snd)))
  smooth_inv := (smooth_drawing d).comp (contDiff_const.prodMk (smooth_inverseDrawing d))
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv τ _ p _ := by rw [inverse_drawing,drawing_inverse]
  right_inv τ _ p _ := by rw [inverse_drawing,drawing_inverse]
  start p _ := drawing_inverse d 0 p
  fixed τ _ p hp := by
    have eq : drawing d τ (inverseDrawing d 0 p) = drawing d 0 (inverseDrawing d 0 p) := by
      unfold drawing
      simp only [show (inverseDrawing d 0 p).2.2 = p.2.2 from rfl,progress_boundary _ _ hp]
    exact eq.trans (drawing_inverse d 0 p)

private theorem endpoint (d : ℝ) (p : Space) :
    (isotopy d).endpoint (drawing d 0 p) = drawing d 1 p := by
  change drawing d 1 (inverseDrawing d 0 (drawing d 0 p)) = _
  rw [inverse_drawing]

/-- Parametrization of the juxtaposed pair with the twist in slot `j`. -/
def pairParam (j i : Fin 2) (p : ℝ × ℝ) : Space :=
  if i = j then lateralShift (fun _ ↦ i.val) (Twist.param 1 p) else rectangleParam i p

private theorem radius_mem {u : ℝ} (hu : u ∈ Icc 0 1) :
    -1/10 + u/5 ∈ Icc (-(1/10):ℝ) (1/10) := ⟨by linarith [hu.1],by linarith [hu.2]⟩

private theorem mul_trig_mem {r f : ℝ} (hr : r ∈ Icc (-(1/10):ℝ) (1/10)) (hf : |f| ≤ 1) :
    r*f ∈ Icc (-(1/10):ℝ) (1/10) := by
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hf (abs_nonneg r)).trans (by simpa using abs_le.mpr hr)

private def crossSection (d v : ℝ) (i : Fin 2) (r : ℝ) : ℝ × ℝ :=
  if i = 0 then (1+r+v,0) else (2+r-v,d*v*(1-v))

private theorem moving_section (d : ℝ) (hd : d ≠ 0) (v : ℝ) (i : Fin 2) {r : ℝ}
    (hr : r ∈ Icc (-(1/10):ℝ) (1/10)) :
    move d v (i.val+1+r,0) = crossSection d v i r := by
  fin_cases i
  · simpa [crossSection] using move_left d v
      (x := 1+r) ⟨by linarith [hr.1],by linarith [hr.2]⟩
  · simpa [crossSection,show (1:ℝ)+1=2 by norm_num] using move_right hd v
      (x := 2+r) ⟨by linarith [hr.1],by linarith [hr.2]⟩

private theorem turn_full (i : Fin 2) {r : ℝ} (hr : r ∈ Icc (-(1/10):ℝ) (1/10)) :
    turn (2*Real.pi) (i.val+1+r,0) = (i.val+1+r,0) := by
  fin_cases i
  · apply turn_left
    norm_num
    constructor <;> linarith [hr.1,hr.2]
  · simpa [Real.cos_two_pi,Real.sin_two_pi,show (1:ℝ)+1=2 by norm_num] using turn_right (2*Real.pi) hr

private theorem standard_section (d : ℝ) (i : Fin 2) (u z : ℝ) :
    shiftedParam i (crossingHorizontal i) (crossingDepth d i) (u,z) =
      let q := crossSection d (crossingTime z) i (-1/10+u/5)
      (q.1,q.2,z) := by
  rw [shiftedParam_apply]
  fin_cases i <;> norm_num [crossSection,crossingHorizontal,crossingDepth] <;> ring

private def turnedSection (j i : Fin 2) (θ r : ℝ) : ℝ × ℝ :=
  if i = j then (i.val+1+r*Real.cos θ,r*Real.sin θ) else (i.val+1+r,0)

private theorem pair_section (j i : Fin 2) (u z : ℝ) :
    pairParam j i (u,z) =
      let q := turnedSection j i ((2*Real.pi)*crossingTime z) (-1/10+u/5)
      (q.1,q.2,z) := by
  by_cases h : i = j
  · simp only [pairParam,turnedSection,ite_eq_left h,lateralShift,Twist.param,Twist.cosine,
      Twist.sine,Twist.angle,Int.cast_one,one_mul,Twist.radius]
    ext <;> ring
  · simp only [pairParam,turnedSection,ite_eq_right h,rectangleParam_apply]
    exact Prod.ext (by ring) rfl

private theorem initial_turn (i : Fin 2) (θ : ℝ) {r : ℝ} (hr : r ∈ Icc (-(1/10):ℝ) (1/10)) :
    turn θ (i.val+1+r,0) = turnedSection 1 i θ r := by
  fin_cases i
  · apply turn_left
    norm_num
    constructor <;> linarith [hr.1,hr.2]
  · simpa [turnedSection,show (1:ℝ)+1=2 by norm_num] using turn_right θ hr

private theorem terminal_turn {d : ℝ} (hd : d = 1 ∨ d = -1) (i : Fin 2) (θ : ℝ) {r : ℝ}
    (hr : r ∈ Icc (-(1/10):ℝ) (1/10)) :
    move d 1 (turn θ (i.val+1+r,0)) = turnedSection 0 i.rev θ r := by
  rw [initial_turn _ _ hr]
  fin_cases i
  · simpa [turnedSection,Fin.rev,show (1:ℝ)+1=2 by norm_num,show 1+r+1 = 2+r by ring] using
      move_left d 1 (x := 1+r) ⟨by linarith [hr.1],by linarith [hr.2]⟩
  · have hc := mul_trig_mem hr (Real.abs_cos_le_one θ)
    have hs := mul_trig_mem hr (Real.abs_sin_le_one θ)
    norm_num [turnedSection,Fin.rev]
    rw [move_one_right hd ⟨by linarith [hc.1],by linarith [hc.2]⟩ hs]
    congr 1
    ring

private def seed (i : Fin 2) (u z : ℝ) : Space := (i.val+1+(-1/10+u/5),0,z)

/-- On the lower half the original twist pair is taken to the crossing pair. -/
private theorem endpoint_lower {d : ℝ} (hd : d ≠ 0) (i : Fin 2) {u z : ℝ}
    (hu : u ∈ Icc 0 1) (hz : z ≤ 1) :
    (isotopy d).endpoint (compressHeight 0 (pairParam 1 i (u,z))) =
      compressHeight 0 (shiftedParam i (crossingHorizontal i) (crossingDepth d i) (u,z)) := by
  have ht := crossingTime_bottom (show z-1 ≤ 1/4 by linarith)
  have two : 2*(z/2)=z := by ring
  have h₀ : progress 0 (z/2) = 0 := by rw [progress,two,ht]; ring
  have h₁ : progress 1 (z/2) = crossingTime z := by rw [progress,two]; ring
  have e := endpoint d (seed i u (z/2))
  rw [pair_section,standard_section]
  simpa only [seed,drawing,sub_zero,sub_self,h₀,h₁,mul_zero,turn_zero,move_zero,
    initial_turn i ((2*Real.pi)*crossingTime z) (radius_mem hu),moving_section d hd _ i (radius_mem hu),
    compressHeight,zero_add] using e

/-- On the upper half the crossing pair is taken to the twist pair in the exchanged slots. -/
private theorem endpoint_upper {d : ℝ} (hd : d = 1 ∨ d = -1) (i : Fin 2) {u z : ℝ}
    (hu : u ∈ Icc 0 1) (hz : 0 ≤ z) :
    (isotopy d).endpoint
      (compressHeight (1/2) (shiftedParam i (crossingHorizontal i) (crossingDepth d i) (u,z))) =
      compressHeight (1/2) (pairParam 0 i.rev (u,z)) := by
  have h₀ : progress 0 (1/2+z/2) = crossingTime z := by
    rw [progress,show 2*(1/2+z/2)-1=z by ring]; ring
  have h₁ : progress 1 (1/2+z/2) = 1 := by
    rw [progress,crossingTime_top (show 3/4 ≤ 2*(1/2+z/2) by linarith)]; ring
  have ne : d ≠ 0 := hd.elim (fun e ↦ e ▸ one_ne_zero) (fun e ↦ e ▸ (by norm_num))
  have e := endpoint d (seed i u (1/2+z/2))
  rw [pair_section,standard_section]
  simpa only [seed,drawing,sub_zero,sub_self,h₀,h₁,mul_one,turn_full i (radius_mem hu),
    moving_section d ne _ i (radius_mem hu),terminal_turn hd i _ (radius_mem hu),
    compressHeight] using e

/-- Both compressed halves of the twist slide are matched by the same relative ambient isotopy. -/
theorem exists_isotopy {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∃ I : AmbientIsotopy,
      (∀ i p, p ∈ unitSquare → I.endpoint (compressHeight 0 (pairParam 1 i p)) =
        compressHeight 0 (shiftedParam i (crossingHorizontal i) (crossingDepth d i) p)) ∧
      (∀ i p, p ∈ unitSquare → I.endpoint (compressHeight (1/2)
        (shiftedParam i (crossingHorizontal i) (crossingDepth d i) p)) =
        compressHeight (1/2) (pairParam 0 i.rev p)) := by
  have ne : d ≠ 0 := hd.elim (fun e ↦ e ▸ one_ne_zero) (fun e ↦ e ▸ (by norm_num))
  exact ⟨isotopy d, fun i _ hp ↦ endpoint_lower ne i hp.1 hp.2.2,
    fun i _ hp ↦ endpoint_upper hd i hp.1 hp.2.1⟩

end

end Turaev94.RibbonGraphs.TwistSlide
