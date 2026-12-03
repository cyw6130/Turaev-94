/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainCollar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a joining collar below the first singular level

Straighten the longitudinal coordinate first. Restrict the transverse change
to a region where the entire width already lies at constant physical height.
Thus straightening preserves the height of the parametrized core everywhere.
Outside a prescribed physical collar it preserves the spatial core itself.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

namespace IntervalReparam

private noncomputable def collarIndex (d t : ℝ) :=
  let b := Real.smoothTransition ((t - d) / d)
  (1 - b) * t + b

private theorem collarIndex_low {d t : ℝ} (hd : 0 < d) (ht : t ≤ d) :
    collarIndex d t = t := by
  simp [collarIndex, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le)]

private theorem collarIndex_high {d t : ℝ} (hd : 0 < d) (ht : 2 * d ≤ t) :
    collarIndex d t = 1 := by
  have h : 1 ≤ (t - d) / d := (le_div_iff₀ hd).mpr (by linarith)
  rw [collarIndex, Real.smoothTransition.one_of_one_le h]
  ring

private theorem collarIndex_mem (d : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    collarIndex d t ∈ Icc (0 : ℝ) 1 := by
  let b := Real.smoothTransition ((t - d) / d)
  have h₀ : 0 ≤ b := Real.smoothTransition.nonneg _
  have h₁ : 0 ≤ 1 - b := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  exact ⟨add_nonneg (mul_nonneg h₁ ht.1) h₀, by
    change (1 - b) * t + b ≤ 1
    linarith [mul_le_mul_of_nonneg_left ht.2 h₁]⟩

/-- Localize a transverse coordinate change in its longitudinal index. The far
fibers use the change at index one. -/
private noncomputable def localize (h : IntervalReparam) (d : ℝ) : IntervalReparam where
  toFun p := h.toFun (collarIndex d p.1, p.2)
  smooth := by
    apply h.smooth.comp
    apply ContDiff.prodMk _ contDiff_snd
    dsimp [collarIndex]
    fun_prop
  bijective t ht := h.bijective _ (collarIndex_mem d ht)
  positive t ht := h.positive _ (collarIndex_mem d ht)

private theorem localize_of_le (h : IntervalReparam) {d t : ℝ} (hd : 0 < d) (ht : t ≤ d) (x : ℝ) :
    (h.localize d).toFun (t,x) = h.toFun (t,x) := by
  simp only [localize, collarIndex_low hd ht]

private theorem localize_of_two_mul_le (h : IntervalReparam) {d t : ℝ} (hd : 0 < d)
    (ht : 2 * d ≤ t) (x : ℝ) : (h.localize d).toFun (t,x) = h.toFun (1,x) := by
  simp only [localize, collarIndex_high hd ht]

end IntervalReparam

namespace RibbonSurface

/-- At a joining end the chart can be made affine at any sufficiently large
speed, with all transverse motion confined to an arbitrarily short physical
collar. For each width the full height function agrees with that obtained
using the longitudinal change alone. -/
theorem exists_freeEnd_sliced_collar (G : RibbonSurface k l) (e : Base) (i : Fin (e.slots k l))
    {margin : ℝ} (hm : 0 < margin) :
    ∃ M > 0, ∀ c ≥ M, ∃ (g h : IntervalReparam) (d : ℝ), 0 < d ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) d,
        G.inwardChart e i g (h.toFun (t,x),t) =
          freeCollarParam i e (G.freeEnd e i).2 c (x,t)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (1/2 : ℝ) 1, g.toFun (x,t) = t ∧ h.toFun (t,x) = x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (G.inwardChart e i g (h.toFun (t,x),t)).2.2 = (G.inwardChart e i g (x,t)).2.2 ∧
        (margin ≤ e.atDistance (G.inwardChart e i g (x,t)).2.2 → h.toFun (t,x) = x) := by
  obtain ⟨M,hM,charts⟩ := G.exists_freeEnd_affine_collar e i
  refine ⟨M,hM,fun c hc ↦ ?_⟩
  have cp := hM.trans_le hc
  obtain ⟨g,h,v,hv,affine,far⟩ := charts c hc
  let d := min (v/2) (min (1/4) (margin/(4*c)))
  have hd : 0 < d := lt_min (half_pos hv) (lt_min (by norm_num) (by positivity))
  have dv : 2*d ≤ v := by linarith [min_le_left (v/2) (min (1/4) (margin/(4*c)))]
  have du : 2*d ≤ 1/2 := by
    have hd' : d ≤ 1/4 := (min_le_right ..).trans (min_le_left ..)
    linarith
  have dm : 2*d*c < margin := by
    have hd' : d ≤ margin/(4*c) := (min_le_right ..).trans (min_le_right ..)
    linarith [(le_div_iff₀ (by positivity : 0 < 4*c)).mp hd']
  have stop (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : 2*d ≤ t) :
      (h.localize d).toFun (t,x) = x := by
    rw [h.localize_of_two_mul_le hd ht]
    exact (far x hx 1 (by norm_num)).2
  have level (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ≤ 2*d)
      (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (G.inwardChart e i g (x,t)).2.2 = e.atDistance (c*t) := by
    obtain ⟨w,hw,rfl⟩ := (h.bijective t ht).surjOn hx
    exact congrArg (fun p : Space ↦ p.2.2) (affine w hw t ⟨ht.1,ht'.trans dv⟩)
  refine ⟨g,h.localize d,d,hd,?_,?_,?_⟩
  · intro x hx t ht
    rw [h.localize_of_le hd ht.2]
    exact affine x hx t ⟨ht.1,by linarith [ht.2]⟩
  · intro x hx t ht
    exact ⟨(far x hx t ht).1, stop x hx t (du.trans ht.1)⟩
  · intro x hx t ht
    by_cases hfar : 2*d ≤ t
    · simp only [stop x hx t hfar, implies_true, and_self]
    have near := (lt_of_not_ge hfar).le
    rw [level t ht near x hx, level t ht near _ (((h.localize d).bijective t ht).mapsTo hx),
      e.atDistance_involutive]
    exact ⟨rfl, fun he ↦ False.elim (by linarith [mul_le_mul_of_nonneg_left near cp.le])⟩

end RibbonSurface

end Turaev94.RibbonGraphs
