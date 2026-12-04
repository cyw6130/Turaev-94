/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeneralCouponBundle

/-!
# Separating the two motions of a rigid bundle turn

In coordinates centered on the first slot, the remaining slots lie in a
disk centered at their midpoint. Two localized disk rotations allow the
spin within each disk and the orbit of the second disk around the first
to run at different heights. The change of clocks is a relative ambient
isotopy, including at the upper boundary where the lifted angles are
nonzero integer multiples of a full turn.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.BundleTwist

open Set Twist CategoryTheory

def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)

private theorem phase_add (u v : ℝ) : phase (u+v) = phase u * phase v := by
  simp [phase,add_mul,Complex.exp_add]

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_cancel (u : ℝ) : phase (-u) * phase u = 1 := by
  rw [← phase_add,neg_add_cancel,phase_zero]

private theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

def diskTurn (c : ℂ) (r θ : ℝ) (w : ℂ) : ℂ :=
  c + phase (θ * Real.smoothTransition (1 + 16 * (r^2 - Complex.normSq (w-c)))) * (w-c)

private theorem diskTurn_normSq (c : ℂ) (r θ : ℝ) (w : ℂ) :
    Complex.normSq (diskTurn c r θ w - c) = Complex.normSq (w-c) := by
  simp only [diskTurn,add_sub_cancel_left,Complex.normSq_eq_norm_sq,norm_mul,phase_norm,one_mul]

private theorem diskTurn_neg (c : ℂ) (r θ : ℝ) (w : ℂ) :
    diskTurn c r (-θ) (diskTurn c r θ w) = w := by
  rw [diskTurn]
  rw [diskTurn_normSq]
  simp only [diskTurn,add_sub_cancel_left,neg_mul,← mul_assoc,phase_cancel,one_mul,add_sub_cancel]

private theorem diskTurn_zero (c : ℂ) (r : ℝ) (w : ℂ) : diskTurn c r 0 w = w := by
  simp [diskTurn,phase_zero]

private theorem diskTurn_inside {c w : ℂ} {r : ℝ} (θ : ℝ) (h : Complex.normSq (w-c) ≤ r^2) :
    diskTurn c r θ w = c + phase θ * (w-c) := by
  rw [diskTurn,Real.smoothTransition.one_of_one_le (by linarith),mul_one]

private theorem diskTurn_outside {c w : ℂ} {r : ℝ} (θ : ℝ) (h : r^2 + 1/16 ≤ Complex.normSq (w-c)) :
    diskTurn c r θ w = w := by
  rw [diskTurn,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero,phase_zero,one_mul,add_sub_cancel]

/-- Midpoint of the tail, measured relative to the first slot. -/
def offset (k : ℕ) : ℝ := (k+1)/2

def spin (k : ℕ) (θ : ℝ) (w : ℂ) :=
  diskTurn 0 (1/8) θ (diskTurn (offset k) (k/2) θ w)

def unspin (k : ℕ) (θ : ℝ) (w : ℂ) :=
  diskTurn (offset k) (k/2) (-θ) (diskTurn 0 (1/8) (-θ) w)

private theorem unspin_spin (k : ℕ) (θ : ℝ) (w : ℂ) : unspin k θ (spin k θ w) = w := by
  simp only [spin,unspin,diskTurn_neg]

private theorem spin_unspin (k : ℕ) (θ : ℝ) (w : ℂ) : spin k θ (unspin k θ w) = w := by
  have undo (c : ℂ) (r : ℝ) (p : ℂ) : diskTurn c r θ (diskTurn c r (-θ) p) = p := by
    simpa only [neg_neg] using diskTurn_neg c r (-θ) p
  simp only [spin,unspin,undo]

def across (p : Space) : ℂ := ⟨p.1-1,p.2.1⟩
def atHeight (z : ℝ) (w : ℂ) : Space := (1+w.re,w.im,z)

private theorem across_atHeight (z : ℝ) (w : ℂ) : across (atHeight z w) = w := by
  apply Complex.ext <;> simp [across,atHeight]

private theorem atHeight_height (z : ℝ) (w : ℂ) : (atHeight z w).2.2 = z := rfl

private theorem atHeight_across (p : Space) : atHeight p.2.2 (across p) = p := by
  rcases p with ⟨x,y,z⟩
  simp [atHeight,across]

/-- Horizontal rotation in complex coordinates agrees with the bundle chart. -/
private theorem across_rotate (θ : ℝ) (p : Space) : across (rotate θ p) = phase θ * across p := by
  apply Complex.ext <;> simp [across,rotate,phase,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] <;> ring

def orbitAngle (n : ℤ) (τ z : ℝ) := angle n z + τ * (angle n (2*z-1) - angle n z)
def relativeAngle (n : ℤ) (τ z : ℝ) := τ * (angle n (2*z) - angle n (2*z-1))

def draw (k : ℕ) (n : ℤ) (τ : ℝ) (p : Space) : Space :=
  atHeight p.2.2 (phase (orbitAngle n τ p.2.2) *
    spin k (relativeAngle n τ p.2.2) (phase (-(angle n p.2.2)) * across p))

def undraw (k : ℕ) (n : ℤ) (τ : ℝ) (p : Space) : Space :=
  atHeight p.2.2 (phase (angle n p.2.2) *
    unspin k (relativeAngle n τ p.2.2) (phase (-(orbitAngle n τ p.2.2)) * across p))

private theorem rev_cancel (u : ℝ) : phase u * phase (-u) = 1 := by rw [mul_comm,phase_cancel]

private theorem inverses (k : ℕ) (n : ℤ) (τ : ℝ) (p : Space) :
    undraw k n τ (draw k n τ p) = p ∧ draw k n τ (undraw k n τ p) = p := by
  constructor <;> simp only [undraw,draw,across_atHeight,atHeight_height,← mul_assoc,phase_cancel,one_mul,
    unspin_spin,spin_unspin,rev_cancel] <;> exact atHeight_across p

private theorem clocks_agree (n : ℤ) {z : ℝ} (h : z ≤ 1/8 ∨ 7/8 ≤ z) :
    angle n (2*z) = angle n z ∧ angle n (2*z-1) = angle n z := by
  rcases h with h|h
  · simp only [angle,crossingTime_bottom (by linarith : 2*z ≤ 1/4),
      crossingTime_bottom (by linarith : 2*z-1 ≤ 1/4),crossingTime_bottom (by linarith : z ≤ 1/4),and_self]
  · simp only [angle,crossingTime_top (by linarith : 3/4 ≤ 2*z),
      crossingTime_top (by linarith : 3/4 ≤ 2*z-1),crossingTime_top (by linarith : 3/4 ≤ z),and_self]

private theorem stationary (k : ℕ) (n : ℤ) (τ : ℝ) (p : Space)
    (o : orbitAngle n τ p.2.2 = angle n p.2.2) (r : relativeAngle n τ p.2.2 = 0) :
    draw k n τ p = p := by
  simp only [draw,o,r,spin,diskTurn_zero,← mul_assoc,rev_cancel,one_mul,atHeight_across]

private theorem collar (k : ℕ) (n : ℤ) (τ : ℝ) (p : Space) (h : p.2.2 ≤ 1/8 ∨ 7/8 ≤ p.2.2) :
    draw k n τ p = p := by
  obtain ⟨l,r⟩ := clocks_agree n h
  apply stationary <;> simp [orbitAngle,relativeAngle,l,r]

private theorem smooth_re : ContDiff ℝ (⊤ : ℕ∞) Complex.re := Complex.reCLM.contDiff
private theorem smooth_im : ContDiff ℝ (⊤ : ℕ∞) Complex.im := Complex.imCLM.contDiff
private theorem smooth_coe : ContDiff ℝ (⊤ : ℕ∞) ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
private theorem smooth_across : ContDiff ℝ (⊤ : ℕ∞) across := by
  have e : across = fun p : Space ↦ ((p.1-1 : ℝ) : ℂ) + (p.2.1 : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [across]
  rw [e]
  exact (smooth_coe.comp (contDiff_fst.sub contDiff_const)).add
    ((smooth_coe.comp (contDiff_fst.comp contDiff_snd)).mul contDiff_const)

attribute [local fun_prop] smooth_re smooth_im smooth_coe smooth_across contDiff_crossingTime

/-- Change the rigid turn to a local spin followed by the orbital motion. -/
def isotopy (k : ℕ) (n : ℤ) : AmbientIsotopy where
  forward q := draw k n q.1 q.2
  backward q := undraw k n q.1 q.2
  smooth := by
    unfold draw atHeight spin diskTurn phase orbitAngle relativeAngle angle
    simp only [Complex.normSq_apply]
    fun_prop (disch := assumption)
  smooth_inv := by
    unfold undraw atHeight unspin diskTurn phase orbitAngle relativeAngle angle
    simp only [Complex.normSq_apply]
    fun_prop (disch := assumption)
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv τ _ p _ := by exact (inverses k n τ p).1
  right_inv τ _ p _ := by exact (inverses k n τ p).2
  start p _ := by exact stationary k n 0 p (by simp [orbitAngle]) (by simp [relativeAngle])
  fixed τ _ p h := by exact collar k n τ p (h.imp (fun e ↦ by rw [e]; norm_num) (fun e ↦ by rw [e]; norm_num))

theorem isotopy_collared (k : ℕ) (n : ℤ) : (isotopy k n).Collared := by
  exact ⟨1/8,by norm_num,fun p hp ↦ collar k n 1 p (hp.imp le_of_lt (fun h ↦ by linarith))⟩

private theorem head_spin (k : ℕ) (θ r : ℝ) (hr : r ∈ Icc (-(1/10):ℝ) (1/10)) :
    spin k θ (r : ℂ) = phase θ * r := by
  have tail : (k / 2 : ℝ)^2 + 1/16 ≤ Complex.normSq ((r:ℂ) - (offset k : ℂ)) := by
    rw [← Complex.ofReal_sub,Complex.normSq_ofReal]
    unfold offset
    nlinarith [hr.2, show (0:ℝ) ≤ k by positivity, mul_nonneg (show (0:ℝ) ≤ k by positivity) (sub_nonneg.mpr hr.2),
      sq_nonneg (r-1/10)]
  have head : Complex.normSq ((r:ℂ)-0) ≤ (1/8:ℝ)^2 := by
    rw [sub_zero,Complex.normSq_ofReal]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1)]
  simp only [spin,diskTurn_outside θ tail,diskTurn_inside θ head,sub_zero,zero_add]

private theorem tail_spin {k : ℕ} (j : Fin k) (θ r : ℝ) (hr : r ∈ Icc (-(1/10):ℝ) (1/10)) :
    let x : ℝ := j.val+1+r
    spin k θ (x:ℂ) = offset k + phase θ * ((x:ℂ) - offset k) := by
  dsimp only
  let x : ℝ := j.val+1+r
  have jj : (j.val:ℝ)+1 ≤ k := by exact_mod_cast j.isLt
  have bounds : -(k / 2 : ℝ) ≤ x - offset k ∧ x - offset k ≤ k/2 := by
    dsimp [x,offset]
    constructor <;> linarith [hr.1,hr.2,show (0:ℝ) ≤ j.val by positivity]
  have size : Complex.normSq ((x:ℂ) - offset k) ≤ (k/2 : ℝ)^2 := by
    rw [← Complex.ofReal_sub,Complex.normSq_ofReal]
    nlinarith [mul_nonneg (sub_nonneg.mpr bounds.2) (sub_nonneg.mpr bounds.1)]
  let v := phase θ * ((x:ℂ) - offset k)
  have vnorm : ‖v‖ ≤ (k/2 : ℝ) := by
    simpa only [v,norm_mul,phase_norm,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_le] using bounds
  have dnonneg : 0 ≤ offset k := by dsimp [offset]; positivity
  have far : 1/2 ≤ ‖(offset k:ℂ) + v‖ := by
    have triangle := norm_sub_le ((offset k:ℂ)+v) v
    rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg dnonneg] at triangle
    dsimp [offset] at triangle ⊢
    linarith
  have head : (1/8:ℝ)^2 + 1/16 ≤ Complex.normSq (((offset k:ℂ)+v)-0) := by
    rw [sub_zero,Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖(offset k:ℂ)+v‖-1/2)]
  change diskTurn _ _ θ (diskTurn _ _ θ (x:ℂ)) = _
  rw [diskTurn_inside θ size,diskTurn_outside θ head]

private theorem apply_rotated (k : ℕ) (n : ℤ) (z : ℝ) (w : ℂ) :
    (isotopy k n).endpoint (rotate (angle n z) (atHeight z w)) =
      atHeight z (phase (angle n (2*z-1)) * spin k (angle n (2*z)-angle n (2*z-1)) w) := by
  change atHeight z (phase (orbitAngle n 1 z) *
    spin k (relativeAngle n 1 z) (phase (-angle n z) * across (rotate _ (atHeight z w)))) = _
  simp only [across_rotate,across_atHeight,← mul_assoc,phase_cancel,one_mul,orbitAngle,relativeAngle]
  congr 4
  ring

private theorem phase_split (α β : ℝ) : phase β * phase (α-β) = phase α := by
  rw [← phase_add,add_sub_cancel]

variable {C : Type*} [Category* C] [CategoryTheory.MonoidalCategory C]
    [CategoryTheory.RightRigidCategory C]

/-- The surface with the head spin and tail spin running in the lower half
and the orbital motion in the upper half. -/
def separated (n : ℤ) (a : SignedColor C) (s : List (SignedColor C)) :=
  (isotopy s.length n).mapColoredSurface (CouponBelt.bundle n (a::s)).val (isotopy_collared ..)

theorem ambientIsotopic_separated (n : ℤ) (a : SignedColor C) (s : List (SignedColor C)) :
    AmbientIsotopic (CouponBelt.bundle n (a::s)).val (separated n a s) :=
  (isotopy s.length n).ambientIsotopic_mapColoredSurface _ (isotopy_collared ..)

private theorem rect_eq (i : Fin k) (u z : ℝ) :
    rectangleParam i (u,z) = atHeight z ((i.val + radius (u,z) : ℝ) : ℂ) := by
  rw [rectangleParam_apply]
  simp only [atHeight,radius,Complex.ofReal_re,Complex.ofReal_im,Prod.mk.injEq,and_true]
  ring

private theorem width_mem {u z : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    radius (u,z) ∈ Icc (-(1/10):ℝ) (1/10) := by
  unfold radius
  exact ⟨by linarith [hu.1],by linarith [hu.2]⟩

/-- The first ribbon turns about its own core in the lower half. -/
theorem head_chart (n : ℤ) (a : SignedColor C) (s : List (SignedColor C)) {u z : ℝ} (hp : (u,z) ∈ unitSquare) :
    (((separated n a s).surface.band (0 : Fin (s.length+1))).param (u,z)) =
      atHeight z (phase (angle n (2*z)) * (radius (u,z) : ℂ)) := by
  change (isotopy s.length n).endpoint ((((CouponBelt.bundle n (a::s)).val.surface.band (0 : Fin (s.length+1))).param (u,z))) = _
  rw [CouponBelt.bundle_chart _ _ _ _ _ hp.2.2,rect_eq,apply_rotated]
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,head_spin _ _ _ (width_mem hp.1),← mul_assoc,phase_split]

/-- Each tail ribbon rotates about the tail midpoint in the lower half.
The midpoint orbits the head in the upper half, when all widths are horizontal. -/
theorem tail_chart (n : ℤ) (a : SignedColor C) (s : List (SignedColor C)) (j : Fin s.length)
    {u z : ℝ} (hp : (u,z) ∈ unitSquare) :
    (((separated n a s).surface.band j.succ).param (u,z)) = atHeight z
      (phase (angle n (2*z-1)) * offset s.length +
       phase (angle n (2*z)) * (((j.val+1+radius (u,z) : ℝ) : ℂ) - offset s.length)) := by
  change (isotopy s.length n).endpoint ((((CouponBelt.bundle n (a::s)).val.surface.band j.succ).param (u,z))) = _
  rw [CouponBelt.bundle_chart _ _ _ _ _ hp.2.2,rect_eq,apply_rotated]
  simp only [Fin.val_succ,Nat.cast_succ,tail_spin j _ _ (width_mem hp.1),mul_add,← mul_assoc,phase_split]

/-- The original common-axis chart in the same horizontal coordinates as both factors. -/
theorem bundle_param (n : ℤ) (s : List (SignedColor C)) (j : Fin s.length) {u z : ℝ} (hz : z ≤ 1) :
    (((CouponBelt.bundle n s).val.surface.band j).param (u,z)) =
      atHeight z (phase (angle n z) * ((j.val + radius (u,z) : ℝ) : ℂ)) := by
  rw [CouponBelt.bundle_chart n s j u z hz,rect_eq]
  have eq := atHeight_across (rotate (angle n z) (atHeight z ((j.val+radius (u,z) : ℝ) : ℂ)))
  rw [across_rotate,across_atHeight] at eq
  exact eq.symm

end Turaev94.RibbonGraphs.BundleTwist
