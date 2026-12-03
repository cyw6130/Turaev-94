/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Twist
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeight
public import Turaev94.RibbonGraphs.RealizationProofs.DrawnBand

/-!
# Drawing a helicoidal band in blackboard position

First move the axis through a circle in the horizontal plane. Each ribbon interval
then points radially away from that circle's center. Change height as a function of
depth to make the radial ribbon visible in the picture plane. The sign of the
height change follows the handedness of the helicoid. Both motions fix the boundary.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace HeightShift

/-- Differential of the retimed height on the whole closed slab, including both planes. -/
theorem hasFDerivAt_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k z : E → ℝ} {K Z : E →L[ℝ] ℝ} {p : E}
    (hk : HasFDerivAt k K p) (hz : HasFDerivAt z Z p) (hp : z p ∈ Icc 0 1) :
    HasFDerivAt (fun q ↦ height (k q) (z q))
      ((Real.exp (k p) / (Real.exp (k p)*z p+(1-z p))^2) •
        (Z + (z p*(1-z p)) • K)) p := by
  let A := Real.exp (k p)
  let d := A*z p+(1-z p)
  have hA : 0 < A := Real.exp_pos _
  have hs : 0 < scale (k p) := by unfold scale; positivity
  have h₁ : scale (k p) < 1 := by unfold scale; apply (div_lt_one (by positivity)).mpr; linarith
  have h₂ : scale (k p) < A := by
    unfold scale
    apply (div_lt_iff₀ (by positivity)).mpr
    change A < A*(1+A)
    nlinarith [sq_pos_of_pos hA]
  have hlt : scale (k p) < d := by
    rcases eq_or_lt_of_le hp.1 with h|h
    · simpa only [d, ← h, mul_zero, sub_zero, zero_add] using h₁
    · dsimp [d]
      nlinarith [mul_pos (sub_pos.mpr h₂) h,
        mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr hp.2)]
  have hd : d ≠ 0 := (hs.trans hlt).ne'
  have he := hk.exp.mul hz
  have hb := he.add (hz.const_sub 1)
  have hsc : Continuous scale := Real.continuous_exp.div
    (continuous_const.add Real.continuous_exp) (fun _ ↦ by positivity)
  have hnear := (hsc.continuousAt.comp hk.continuousAt).eventually_lt hb.continuousAt hlt
  apply HasFDerivAt.congr_of_eventuallyEq _ (f := fun q ↦
    Real.exp (k q)*z q / (Real.exp (k q)*z q+(1-z q))) ?_
  · simp only [div_eq_mul_inv]
    apply (he.mul ((hasDerivAt_inv hd).comp_hasFDerivAt p hb)).congr_fderiv
    ext w
    dsimp [d,A] at hd ⊢
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
    field_simp [hd]
    ring
  · filter_upwards [hnear] with q hq
    have hpos : 0 < scale (k q) := by unfold scale; positivity
    change scale (k q) < Real.exp (k q)*z q+(1-z q) at hq
    have hge : 1 ≤ (Real.exp (k q)*z q+(1-z q))/scale (k q) := (one_le_div hpos).mpr hq.le
    dsimp only [height,positivePart]
    rw [Real.smoothTransition.one_of_one_le hge, mul_one, add_sub_cancel,
      mul_div_cancel₀ _ hpos.ne']

end HeightShift

namespace Curl

/-- Horizontal translation of a helicoid to a band of mean radius `R`. -/
def orbit (n : ℤ) (R t : ℝ) (p : Space) : Space :=
  (p.1+t*R*(Twist.cosine n p.2.2-1),p.2.1+t*R*Twist.sine n p.2.2,p.2.2)

def orbitIsotopy (n : ℤ) (R : ℝ) : AmbientIsotopy where
  forward p := orbit n R p.1 p.2
  backward p := orbit n R (-p.1) p.2
  smooth := by
    have hc := Twist.smooth_cosine n
    have hs := Twist.smooth_sine n
    unfold orbit
    fun_prop
  smooth_inv := by
    have hc := Twist.smooth_cosine n
    have hs := Twist.smooth_sine n
    unfold orbit
    fun_prop
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv _ _ _ _ := by simp [orbit]
  right_inv _ _ _ _ := by simp [orbit]
  start _ _ := by simp [orbit]
  fixed t _ p hp := by
    obtain ⟨hc,hs⟩ := Twist.boundary_angle n (z := p.2.2) (by rcases hp with h|h <;> rw [h] <;> norm_num)
    simp [orbit,hc,hs]

/-- A boundary-fixing vertical motion controlled by depth. -/
def tilt (b : ℝ) : AmbientIsotopy where
  forward p := (p.2.1,p.2.2.1,HeightShift.height (p.1*b*p.2.2.1) p.2.2.2)
  backward p := (p.2.1,p.2.2.1,HeightShift.height (-(p.1*b*p.2.2.1)) p.2.2.2)
  smooth := by fun_prop
  smooth_inv := by fun_prop
  maps_slab _ _ _ hp := HeightShift.height_mem _ hp
  inv_maps_slab _ _ _ hp := HeightShift.height_mem _ hp
  left_inv t _ p hp := by simp [HeightShift.height_add _ _ hp, HeightShift.height_zero hp]
  right_inv t _ p hp := by simp [HeightShift.height_add _ _ hp, HeightShift.height_zero hp]
  start p hp := by simp [HeightShift.height_zero hp]
  fixed t _ p hp := by simp [HeightShift.height_boundary _ hp]

/-- The spatial motion drawing a right- or left-handed helicoid. -/
def isotopy (n : ℤ) (R : ℝ) := (orbitIsotopy n R).trans (tilt n)

def param (n : ℤ) (R : ℝ) (p : ℝ × ℝ) : Space :=
  let r := R + Twist.radius p
  (1-R+r*Twist.cosine n p.2,r*Twist.sine n p.2,
    HeightShift.height ((n:ℝ)*(r*Twist.sine n p.2)) p.2)

/-- The endpoint formula holds at the two edges and throughout the band. -/
theorem endpoint_param (n : ℤ) (R : ℝ) (p : ℝ × ℝ) :
    (isotopy n R).endpoint (Twist.param n p) = param n R p := by
  dsimp [isotopy, AmbientIsotopy.endpoint, AmbientIsotopy.trans, orbitIsotopy, orbit,
    tilt, param, Twist.param]
  congr 1
  · ring
  · congr 1
    · ring
    · congr 2 <;> ring

end Curl

end

end Turaev94.RibbonGraphs
