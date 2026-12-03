/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlProfile

/-!
# Double points and the three singular horizontal fibers of a curl

Folding the two halves of the spiral onto its first half identifies points with
the same horizontal coordinate. Reflection interchanges their heights. This singles
out the two branches at the crossing and determines the ordinary strand at each
extremum.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl

open Set
open scoped ContDiff

noncomputable section

theorem angle_one_quarter : Twist.angle 1 (1/4) = 0 := by
  rw [Twist.angle,crossingTime_bottom le_rfl,mul_zero]

theorem coreX_strictAntiOn {R : ℝ} (hr : 0 < R) : StrictAntiOn (coreX R) (Icc (1/4) (1/2)) := by
  have hm (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) (1/2)) : Twist.angle 1 x ∈ Icc 0 Real.pi :=
    ⟨angle_one_quarter ▸ angle_one_monotone hx.1, angle_one_half ▸ angle_one_monotone hx.2⟩
  intro x hx y hy h
  have h' := angle_one_strictMonoOn (show x ∈ Icc (1/4) (3/4) from ⟨hx.1,by linarith [hx.2]⟩)
    (show y ∈ Icc (1/4) (3/4) from ⟨hy.1,by linarith [hy.2]⟩) h
  exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.strictAntiOn_cos (hm _ hx) (hm _ hy) h') hr) _

theorem coreX_collar (R : ℝ) {t : ℝ} (ht : t ≤ 1/4 ∨ 3/4 ≤ t) : coreX R t = 1 := by
  rw [coreX,(Twist.boundary_angle 1 ht).1]
  ring

private theorem coreX_lt_of_le_half {R x y : ℝ} (hr : 0 < R) (hy : y ∈ Ioc (1/4) (1/2))
    (h : x < y) : coreX R y < coreX R x := by
  rcases le_or_gt x (1/4) with hx|hx
  · rw [coreX_collar R (.inl hx),← coreX_collar R (.inl (le_rfl : (1/4:ℝ) ≤ 1/4))]
    exact coreX_strictAntiOn hr ⟨le_rfl,by norm_num⟩ ⟨hy.1.le,hy.2⟩ hy.1
  · exact coreX_strictAntiOn hr ⟨hx.le,h.le.trans hy.2⟩ ⟨hy.1.le,hy.2⟩ h

theorem hasDerivAt_coreX (R t : ℝ) : HasDerivAt (coreX R) (R*(-Twist.sine 1 t*deriv (Twist.angle 1) t)) t :=
  ((hasDerivAt_cosine_one t).const_mul R).const_add (1-R)

theorem sine_one_pos {t : ℝ} (ht : t ∈ Ioo (1/4) (1/2)) : 0 < Twist.sine 1 t := by
  have hi : t ∈ Icc (1/4:ℝ) (3/4) := ⟨ht.1.le,by linarith [ht.2]⟩
  apply Real.sin_pos_of_pos_of_lt_pi
  · rw [← angle_one_quarter]
    exact angle_one_strictMonoOn ⟨le_rfl,by norm_num⟩ hi ht.1
  · rw [← angle_one_half]
    exact angle_one_strictMonoOn hi (by constructor <;> norm_num) ht.2

theorem deriv_coreX_neg {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo (1/4) (1/2)) : deriv (coreX R) t < 0 := by
  rw [(hasDerivAt_coreX R t).deriv]
  exact mul_neg_of_pos_of_neg hR (mul_neg_of_neg_of_pos (neg_neg_of_pos (sine_one_pos ht))
    (angle_one_deriv_pos ⟨ht.1,by linarith [ht.2]⟩))

theorem deriv_coreX_reflect (R t : ℝ) : deriv (coreX R) (1-t) = -deriv (coreX R) t := by
  have h := congrArg (fun f : ℝ → ℝ ↦ deriv f t) (funext (coreX_reflect R))
  change deriv (fun x ↦ coreX R (1-x)) t = deriv (coreX R) t at h
  rw [deriv_comp_const_sub] at h
  linarith

/-- The three distinguished parameters on the first half of the core.
The partner parameters for the top half are obtained by reflection. -/
structure Levels (R : ℝ) extends Profile R where
  radius_pos : 0 < R
  cross : ℝ
  cross_mem : cross ∈ Ioo (1/4) peak
  cross_height : coreZ R cross = 1/2
  ordinary : ℝ
  ordinary_mem : ordinary ∈ Ioo 0 cross
  ordinary_height : coreZ R ordinary = coreZ R (1-peak)

namespace Profile

theorem peak_above_half {R : ℝ} (P : Profile R) : 1/2 < coreZ R P.peak := by
  have hp := P.peak_mem
  rw [← coreZ_half R]
  exact P.middle_strictAntiOn ⟨le_rfl,by linarith [hp.2]⟩ ⟨hp.2.le,by linarith [hp.2]⟩ hp.2

theorem valley_below_half {R : ℝ} (P : Profile R) : coreZ R (1-P.peak) < 1/2 := by
  rw [coreZ_reflect R ⟨by linarith [P.peak_mem.1],by linarith [P.peak_mem.2]⟩]
  linarith [P.peak_above_half]

theorem nonempty_levels {R : ℝ} (P : Profile R) (hR : 0 < R) : Nonempty (Levels R) := by
  obtain ⟨c,hc,h⟩ := P.exists_crossing_parameter
  have ht : 1-P.peak ∈ Ioo 0 1 := ⟨by linarith [P.peak_mem.2],by linarith [P.peak_mem.1]⟩
  have hz₀ : coreZ R 0 = 0 := coreZ_collar _ ⟨le_rfl,zero_le_one⟩ (.inl (by norm_num))
  have hval : 0 < coreZ R (1-P.peak) := by
    have h' := HeightShift.strictMonoOn_height (R*Twist.sine 1 (1-P.peak))
      (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1
    rwa [HeightShift.height_boundary _ (.inl rfl)] at h'
  have hh := P.valley_below_half
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by linarith [hc.1] : 0 ≤ c)
    (smooth_coreZ R).continuous.continuousOn
    (show coreZ R (1-P.peak) ∈ Icc (coreZ R 0) (coreZ R c) by rw [hz₀,h]; exact ⟨hval.le,hh.le⟩)
  refine ⟨⟨P,hR,c,hc,h,a,⟨ha.1.lt_of_ne ?_,ha.2.lt_of_ne ?_⟩,he⟩⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

end Profile

namespace Levels

variable {R : ℝ} (L : Levels R)

theorem peak_dom : L.peak ∈ Icc 0 1 := ⟨by linarith [L.peak_mem.1],by linarith [L.peak_mem.2]⟩
theorem cross_dom : L.cross ∈ Icc 0 1 := ⟨by linarith [L.cross_mem.1],L.cross_mem.2.le.trans L.peak_dom.2⟩
theorem ordinary_dom : L.ordinary ∈ Icc 0 1 := ⟨L.ordinary_mem.1.le,L.ordinary_mem.2.le.trans L.cross_dom.2⟩

theorem valley_fiber {t : ℝ} (ht : t ∈ Icc 0 1) :
    coreZ R t = coreZ R (1-L.peak) ↔ t = L.ordinary ∨ t = 1-L.peak := by
  have hpp : L.peak ≤ 1-L.peak := by linarith [L.peak_mem.2]
  constructor
  · intro h
    rcases le_or_gt t L.peak with h₁|h₁
    · exact .inl (L.bottom_strictMonoOn.injOn ⟨ht.1,h₁⟩
        ⟨L.ordinary_mem.1.le,L.ordinary_mem.2.le.trans L.cross_mem.2.le⟩ (h.trans L.ordinary_height.symm))
    rcases le_or_gt t (1-L.peak) with h₂|h₂
    · exact .inr (L.middle_strictAntiOn.injOn ⟨h₁.le,h₂⟩ ⟨hpp,le_rfl⟩ h)
    · exact .inr (L.top_strictMonoOn.injOn ⟨h₂.le,ht.2⟩ ⟨le_rfl,by linarith [L.peak_dom.1]⟩ h)
  · rintro (rfl|rfl)
    · exact L.ordinary_height
    · rfl

theorem peak_fiber {t : ℝ} (ht : t ∈ Icc 0 1) :
    coreZ R t = coreZ R L.peak ↔ t = 1-L.ordinary ∨ t = L.peak := by
  have hr : 1-t ∈ Icc 0 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have he := L.valley_fiber hr
  rw [coreZ_reflect R ht,coreZ_reflect R L.peak_dom] at he
  constructor
  · intro h
    rcases he.mp (by rw [h]) with h'|h'
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · rintro (h|rfl)
    · linarith [he.mpr (.inl (by linarith))]
    · rfl

theorem crossing_fiber {t : ℝ} (ht : t ∈ Icc 0 1) :
    coreZ R t = 1/2 ↔ t = L.cross ∨ t = 1/2 ∨ t = 1-L.cross := by
  have hp := L.peak_mem
  have hc := L.cross_mem
  have hr : coreZ R (1-L.cross) = 1/2 := by rw [coreZ_reflect R L.cross_dom,L.cross_height]; norm_num
  constructor
  · intro h
    rcases le_or_gt t L.peak with h₁|h₁
    · exact .inl (L.bottom_strictMonoOn.injOn ⟨ht.1,h₁⟩ ⟨L.cross_dom.1,hc.2.le⟩ (h.trans L.cross_height.symm))
    rcases le_or_gt t (1-L.peak) with h₂|h₂
    · exact .inr (.inl (L.middle_strictAntiOn.injOn ⟨h₁.le,h₂⟩
        ⟨hp.2.le,by linarith [hp.2]⟩ (h.trans (coreZ_half R).symm)))
    · exact .inr (.inr (L.top_strictMonoOn.injOn ⟨h₂.le,ht.2⟩
        ⟨by linarith [hc.2],by linarith [L.cross_dom.1]⟩ (h.trans hr.symm)))
  · rintro (rfl|rfl|rfl)
    exacts [L.cross_height,coreZ_half R,hr]

theorem peak_left_ordinary : coreX R L.peak < coreX R L.ordinary :=
  coreX_lt_of_le_half L.radius_pos ⟨L.peak_mem.1,L.peak_mem.2.le⟩ (L.ordinary_mem.2.trans L.cross_mem.2)

theorem half_left_cross : coreX R (1/2) < coreX R L.cross :=
  coreX_lt_of_le_half L.radius_pos ⟨by norm_num,le_rfl⟩ (L.cross_mem.2.trans L.peak_mem.2)

include L in
private theorem coreX_lt_one {t : ℝ} (ht : t ∈ Ioo (1/4) (3/4)) : coreX R t < 1 := by
  rw [← coreX_collar R (.inl (le_rfl : (1/4:ℝ) ≤ 1/4))]
  rcases le_or_gt t (1/2) with h|h
  · exact coreX_lt_of_le_half L.radius_pos ⟨ht.1,h⟩ ht.1
  · rw [← coreX_reflect R t]
    exact coreX_lt_of_le_half L.radius_pos ⟨by linarith [ht.2],by linarith⟩ (by linarith [ht.2])

/-- The only distinct parameters with the same picture are the crossing pair. -/
theorem coincidence {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x < y)
    (hh : coreX R x = coreX R y) (hz : coreZ R x = coreZ R y) : x = L.cross ∧ y = 1-L.cross := by
  have outside (t : ℝ) (ht : t ∉ Ioo (1/4:ℝ) (3/4)) : t ≤ 1/4 ∨ 3/4 ≤ t := by
    simpa only [mem_Ioo,not_and_or,not_lt] using ht
  have eq_out (x y : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (h : coreX R x = coreX R y)
      (e : coreZ R x = coreZ R y) (ho : x ∉ Ioo (1/4:ℝ) (3/4)) : x = y := by
    rw [coreX_collar R (outside _ ho)] at h
    by_cases h' : y ∈ Ioo (1/4:ℝ) (3/4)
    · linarith [L.coreX_lt_one h']
    · rwa [coreZ_collar R hx (outside _ ho),coreZ_collar R hy (outside _ h')] at e
  have hi : x ∈ Ioo (1/4:ℝ) (3/4) := by
    by_contra h
    exact hxy.ne (eq_out x y hx hy hh hz h)
  have hj : y ∈ Ioo (1/4:ℝ) (3/4) := by
    by_contra h
    exact hxy.ne' (eq_out y x hy hx hh.symm hz.symm h)
  have hj' : 1/2 < y := by
    by_contra! h
    exact (coreX_lt_of_le_half L.radius_pos ⟨hj.1,h⟩ hxy).ne' hh
  have hi' : x < 1/2 := by
    by_contra! h
    rw [← coreX_reflect R x,← coreX_reflect R y] at hh
    exact (coreX_lt_of_le_half L.radius_pos (x := 1-y) (y := 1-x)
      ⟨by linarith [hi.2],by linarith⟩ (by linarith)).ne hh
  have ex : x = 1-y := coreX_strictAntiOn L.radius_pos |>.injOn ⟨hi.1.le,hi'.le⟩
    ⟨by linarith [hj.2],by linarith⟩ (hh.trans (coreX_reflect R y).symm)
  have hv : coreZ R x = 1/2 := by linarith [ex ▸ coreZ_reflect R hy]
  rcases (L.crossing_fiber hx).mp hv with h|h|h
  · exact ⟨h,by linarith⟩
  · linarith
  · linarith [L.cross_mem.2,L.peak_mem.2]

end Levels

end

end Turaev94.RibbonGraphs.Curl
