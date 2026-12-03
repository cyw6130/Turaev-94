/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.BendChart

/-!
# Free bases and collars of the quadratic bends

The radial charts agree with the prescribed elementary bends on both bases. In the
middle half of the parameter interval every point of the cup lies strictly below its
upper collar. On either wing the horizontal coordinate is constant in the core parameter.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.QuadraticBend

open Set

noncomputable section

abbrev cupBand (dir : Base) := band 1 1 one_ne_zero dir
abbrev capBand (dir : Base) := band (-1) 0 (neg_ne_zero.mpr one_ne_zero) dir

theorem horizontal_lower {t : ℝ} (ht : t ≤ 1/4) : horizontal t = -1 := by
  rw [horizontal, crossingTime_bottom ht]
  ring

theorem horizontal_upper {t : ℝ} (ht : 3/4 ≤ t) : horizontal t = 1 := by
  rw [horizontal, crossingTime_top ht]
  ring

theorem point_base (s : ℝ) (e : Base) :
    point 1 1 (s, e.coordinate) = Bend.param 1 1 (s, e.coordinate) := by
  rw [Bend.cup_base_point]
  cases e <;> norm_num [point, Base.coordinate, depth, horizontal_lower (by norm_num : (0:ℝ) ≤ 1/4),
    horizontal_upper (by norm_num : (3:ℝ)/4 ≤ 1)]

theorem reflect_point (p : ℝ × ℝ) : Bend.reflect (point 1 1 p) = point (-1) 0 p := by
  simp only [Bend.reflect, point, one_mul, neg_one_mul, Prod.mk.injEq, true_and]
  constructor <;> ring

theorem cup_base (dir e : Base) : (cupBand dir).base e = standardInterval (Bend.wingIndex e) 1 := by
  rw [← Bend.cup_base dir e]
  exact congrArg (fun g : ℝ → Space ↦ g '' Icc 0 1) (funext fun s ↦ point_base s e)

theorem cap_base (dir e : Base) :
    (capBand dir).base e = standardInterval (Bend.wingIndex e).rev 0 := by
  rw [← Bend.cap_base dir e]
  apply congrArg (fun g : ℝ → Space ↦ g '' Icc 0 1)
  funext s
  change point (-1) 0 (s, e.coordinate) = Bend.param (-1) 0 (s, e.coordinate)
  rw [← reflect_point, ← Bend.reflect_param, point_base]

theorem height_bounds (dir : Base) {p : Space} (hp : p ∈ (cupBand dir).support) :
    p.2.2 ∈ Icc (7/10) 1 := by
  obtain ⟨⟨s,t⟩, ⟨hs,ht⟩, rfl⟩ := hp
  have hr : Bend.radial s ∈ Icc (2/5) (3/5) := by
    unfold Bend.radial
    constructor <;> linarith [hs.1, hs.2]
  have lo : 0 ≤ depth t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hi : depth t ≤ 1/4 := by unfold depth; nlinarith [sq_nonneg (t-1/2)]
  change 1-1*Bend.radial s*depth t ∈ _
  constructor
  · nlinarith [hr.2, mul_nonneg (sub_nonneg.mpr hi) (by linarith [hr.1] : 0 ≤ Bend.radial s)]
  · linarith [mul_nonneg (by linarith [hr.1] : 0 ≤ Bend.radial s) lo]

private theorem wing {s t : ℝ} (hs : s ∈ Icc 0 1) (h : Bend.radial s*depth t ≤ 1/50) :
    t ≤ 1/4 ∨ 3/4 ≤ t := by
  by_contra! hm
  have ht : 3/16 ≤ depth t := by
    unfold depth
    nlinarith [mul_nonneg (sub_nonneg.mpr hm.1.le) (sub_nonneg.mpr hm.2.le)]
  have hr : 2/5 ≤ Bend.radial s := by unfold Bend.radial; linarith [hs.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ depth t)]

private theorem exists_parameter {s h : ℝ} (hs : s ∈ Icc 0 1) (hh : h ∈ Icc 0 (1/50)) :
    ∃ t ∈ Icc 0 (1/4), Bend.radial s * depth t = h := by
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/4)
    (show ContinuousOn (fun t ↦ Bend.radial s * depth t) _ by unfold depth; fun_prop)
  constructor
  · simpa only [depth, zero_mul, mul_zero] using hh.1
  · change h ≤ Bend.radial s * ((1/4)*(1-1/4))
    unfold Bend.radial
    linarith [hh.2, hs.1]

theorem cup_collar (dir : Base) (p : Space) (hz : p.2.2 ∈ Icc (1-1/50) 1) :
    p ∈ (cupBand dir).support ↔ ∃ i : Fin 2, p ∈ standardInterval i p.2.2 := by
  obtain ⟨x,y,z⟩ := p
  have base (s : ℝ) (hs : s ∈ Icc 0 1) (e : Base) :
      point 1 1 (s,e.coordinate) ∈ standardInterval (Bend.wingIndex e) 1 :=
    cup_base dir e ▸ (show point 1 1 (s,e.coordinate) ∈ (cupBand dir).base e from ⟨s,hs,rfl⟩)
  constructor
  · rintro ⟨⟨s,t⟩, ⟨hs,ht⟩, he⟩
    change point 1 1 (s,t) = (x,y,z) at he
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have drop : Bend.radial s*depth t ≤ 1/50 := by
      change 1-1/50 ≤ 1-1*Bend.radial s*depth t ∧ _ at hz
      linarith [hz.1]
    obtain lo | hi := wing hs drop
    · refine ⟨0, ?_, rfl, rfl⟩
      simpa only [point, Base.coordinate, Bend.wingIndex, horizontal_lower lo, horizontal_lower (by norm_num : (0:ℝ) ≤ 1/4)]
        using (base s hs .bottom).1
    · refine ⟨1, ?_, rfl, rfl⟩
      simpa only [point, Base.coordinate, Bend.wingIndex, horizontal_upper hi, horizontal_upper (by norm_num : (3:ℝ)/4 ≤ 1)]
        using (base s hs .top).1
  · rintro ⟨i, hi⟩
    have hb : (x,y,1) ∈ standardInterval i 1 := ⟨hi.1, hi.2.1, rfl⟩
    have exists_base : ∃ e : Base, Bend.wingIndex e = i := by
      fin_cases i
      · exact ⟨.bottom, rfl⟩
      · exact ⟨.top, rfl⟩
    obtain ⟨e, rfl⟩ := exists_base
    rw [← cup_base dir e] at hb
    obtain ⟨s,hs,he⟩ := hb
    have hx := congrArg Prod.fst he
    have hy := congrArg (fun p : Space ↦ p.2.1) he
    change 3/2+1*Bend.radial s*horizontal e.coordinate = x at hx
    change 0 = y at hy
    subst y
    obtain ⟨t, ht, ht'⟩ := exists_parameter hs (h := 1-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    cases e with
    | bottom =>
      refine ⟨(s,t), ⟨hs, ht.1, ht.2.trans (by norm_num)⟩, ?_⟩
      change point 1 1 (s,t) = (x,0,z)
      simp only [point, Prod.mk.injEq, true_and, horizontal_lower ht.2, one_mul]
      rw [Base.coordinate, horizontal_lower (by norm_num : (0:ℝ) ≤ 1/4), one_mul] at hx
      exact ⟨hx, by linarith⟩
    | top =>
      refine ⟨(s,1-t), ⟨hs, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩, ?_⟩
      change point 1 1 (s,1-t) = (x,0,z)
      rw [Base.coordinate, horizontal_upper (by norm_num : (3:ℝ)/4 ≤ 1), one_mul] at hx
      simp only [point, horizontal_upper (show 3/4 ≤ 1-t by linarith [ht.2]), one_mul,
        Prod.mk.injEq, true_and, show depth (1-t) = depth t by unfold depth; ring]
      exact ⟨hx, by linarith⟩

theorem mem_cap_iff (dir : Base) (p : Space) :
    p ∈ (capBand dir).support ↔ Bend.reflect p ∈ (cupBand dir).support := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv, (congrArg Bend.reflect (reflect_point v)).symm.trans
      (Bend.reflect_reflect _ ) |>.symm⟩
  · rintro ⟨v,hv,h⟩
    change point 1 1 v = Bend.reflect p at h
    exact ⟨v, hv, (reflect_point v).symm.trans ((congrArg Bend.reflect h).trans (Bend.reflect_reflect _))⟩

end

end Turaev94.RibbonGraphs.QuadraticBend
