/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedCoreParam
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Local features in compressed strip coordinates

Critical points retain their Morse type, since the second derivative is
scaled by a positive factor. The sign of a directed tangent is independent
of the direction in which the longitudinal parameter traverses the strip.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CoreCompression

open Set Filter CategoryTheory StandardProjection
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t a b : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {K : ColoredRibbonSurface C a b}
    {plane : Base} {offset margin : ℝ} {p : G.surface.CorePoint} {q : K.surface.CorePoint}
    (h : CoreCompression G K plane offset margin p q)

include h

theorem critical_iff : (K.surface.tangent q).2 = 0 ↔ (G.surface.tangent p).2 = 0 := by
  rw [h.tangent_height]
  simp [h.speed_ne_zero]

omit h in
private theorem directed_sign {a b v x : ℝ} (h : 0 < (b*v)*a) : 0 < b*(x*v) ↔ 0 < a*x := by
  have he : ((b*v)*a)*(a*x) = (b*(x*v))*a^2 := by ring
  have ha : a ≠ 0 := by rintro rfl; simp at h
  exact ((mul_pos_iff_of_pos_right (sq_pos_of_ne_zero ha)).symm.trans
    ((he ▸ Iff.rfl : 0 < (b*(x*v))*a^2 ↔ 0 < ((b*v)*a)*(a*x)))).trans (mul_pos_iff_of_pos_left h)

theorem sign_height : 0 < K.surface.direction q.1 * (K.surface.tangent q).2 ↔
    0 < G.surface.direction p.1 * (G.surface.tangent p).2 := by
  rw [h.tangent_height,← mul_div_assoc,div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
  exact directed_sign h.direction

theorem sign_width (hf : margin < plane.atDistance (G.surface.location p).2) :
    0 < K.surface.direction q.1 * (K.surface.tangent q).1 ↔
      0 < G.surface.direction p.1 * (G.surface.tangent p).1 := by
  rw [h.tangent_width hf]
  exact directed_sign h.direction

theorem slope (hf : margin < plane.atDistance (G.surface.location p).2) :
    (K.surface.tangent q).1 / (K.surface.tangent q).2 =
      2 * ((G.surface.tangent p).1 / (G.surface.tangent p).2) := by
  rw [h.tangent_width hf,h.tangent_height]
  by_cases hz : (G.surface.tangent p).2 = 0
  · simp [hz]
  · field_simp [h.speed_ne_zero,hz]

private theorem second_ne_zero_of_critical {D : StandardProjection G} (hg : D.IsGeneric)
    (hz : (G.surface.tangent p).2 = 0) :
    deriv (deriv (K.surface.heightFunction q.1)) q.2.val ≠ 0 := by
  rw [h.second_height hz]
  rcases hg.critical_extremum p hz with hm|hm
  · exact div_ne_zero (mul_ne_zero (hg.min_nondegenerate p hm).ne' (pow_ne_zero _ h.speed_ne_zero)) (by norm_num)
  · exact div_ne_zero (mul_ne_zero (hg.max_nondegenerate p hm).ne (pow_ne_zero _ h.speed_ne_zero)) (by norm_num)

omit h in
private theorem second_zero_of_both {f : ℝ → ℝ} {x : ℝ} (hm : IsLocalMin f x) (hx : IsLocalMax f x) :
    deriv (deriv f) x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ ↦ f x := hm.and hx |>.mono fun _ v ↦ le_antisymm v.2 v.1
  have hd : deriv f =ᶠ[𝓝 x] fun _ ↦ 0 := by simpa only [deriv_const'] using he.deriv
  rw [hd.deriv_eq,deriv_const]

theorem minimum_of_minimum {D : StandardProjection G} (hg : D.IsGeneric) (hm : (Event.minimum p).Occurs) :
    (Event.minimum q).Occurs := by
  have z := (G.surface.heightFunction_deriv_eq_tangent_snd p).symm.trans hm.2.deriv_eq_zero
  have hz := (K.surface.heightFunction_deriv_eq_tangent_snd q).trans (h.critical_iff.mpr z)
  refine ⟨h.interior hm.1,isLocalMin_of_deriv_deriv_pos ?_ hz (K.surface.smooth_projectedCore q.1).snd.continuous.continuousAt⟩
  rw [h.second_height z]
  exact div_pos (mul_pos (hg.min_nondegenerate p hm) (sq_pos_of_ne_zero h.speed_ne_zero)) (by norm_num)

theorem maximum_of_maximum {D : StandardProjection G} (hg : D.IsGeneric) (hm : (Event.maximum p).Occurs) :
    (Event.maximum q).Occurs := by
  have z := (G.surface.heightFunction_deriv_eq_tangent_snd p).symm.trans hm.2.deriv_eq_zero
  have hz := (K.surface.heightFunction_deriv_eq_tangent_snd q).trans (h.critical_iff.mpr z)
  refine ⟨h.interior hm.1,isLocalMax_of_deriv_deriv_neg ?_ hz (K.surface.smooth_projectedCore q.1).snd.continuous.continuousAt⟩
  rw [h.second_height z]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hg.max_nondegenerate p hm)
    (sq_pos_of_ne_zero h.speed_ne_zero)) (by norm_num)

theorem minimum_iff {D : StandardProjection G} (hg : D.IsGeneric) :
    (Event.minimum q).Occurs ↔ (Event.minimum p).Occurs := by
  refine ⟨fun hm ↦ ?_,h.minimum_of_minimum hg⟩
  have z := h.critical_iff.mp ((K.surface.heightFunction_deriv_eq_tangent_snd q).symm.trans hm.2.deriv_eq_zero)
  exact (hg.critical_extremum p z).resolve_right fun hx ↦ h.second_ne_zero_of_critical hg z
    (second_zero_of_both hm.2 (h.maximum_of_maximum hg hx).2)

theorem maximum_iff {D : StandardProjection G} (hg : D.IsGeneric) :
    (Event.maximum q).Occurs ↔ (Event.maximum p).Occurs := by
  refine ⟨fun hm ↦ ?_,h.maximum_of_maximum hg⟩
  have z := h.critical_iff.mp ((K.surface.heightFunction_deriv_eq_tangent_snd q).symm.trans hm.2.deriv_eq_zero)
  exact (hg.critical_extremum p z).resolve_left fun hx ↦ h.second_ne_zero_of_critical hg z
    (second_zero_of_both (h.minimum_of_minimum hg hx).2 hm.2)

end Turaev94.RibbonGraphs.CoreCompression
