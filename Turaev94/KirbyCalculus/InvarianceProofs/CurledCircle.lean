/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.Moves
import Turaev94.KirbyCalculus.Presentations
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A unit-framed circle with one projected crossing

Rotate the horizontal diameter of the round circle about a vertical axis,
with rotation angle depending on height. The two ends of its equatorial
diameter then project to the center and have distinct depths. Choosing the
nearer end realizes either blackboard framing.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open Set Real RibbonGraphs
open scoped ContDiff

noncomputable section

namespace KirbySign

variable (s : KirbySign) (c : ℂ) (r : ℝ)

/-- Planar coordinates of the curled circle at polar angle `t`. -/
def curlPlane (t : ℝ) : ℂ :=
  c + ⟨r * (cos t * sin (sin t)), r * sin t⟩

/-- Depth of the spatial lift, positive toward the viewer. -/
def curlDepth (t : ℝ) : ℝ :=
  -(s.framing : ℝ) * r * (cos t * cos (sin t))

theorem deriv_curlPlane (t : ℝ) :
    deriv (curlPlane c r) t =
      Complex.mk (r * (-sin t * sin (sin t) + cos t * (cos (sin t) * cos t))) (r * cos t) := by
  have h := (((hasDerivAt_cos t).mul ((hasDerivAt_sin _).comp t (hasDerivAt_sin t))).const_mul r)
  have g := (hasDerivAt_sin t).const_mul r
  exact ((Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (h.prodMk g)).const_add c).deriv

private theorem sin_sin_ne {t : ℝ} (h : sin t ≠ 0) : sin (sin t) ≠ 0 :=
  fun he ↦ h ((sin_eq_zero_iff_of_lt_of_lt
    (by linarith [neg_one_le_sin t, pi_gt_three]) (by linarith [sin_le_one t, pi_gt_three])).mp he)

private abbrev equator₀ : LinkParameter 1 :=
  (0, ⟨0, le_rfl, two_pi_pos⟩)

private abbrev equatorπ : LinkParameter 1 :=
  (0, ⟨π, pi_pos.le, by linarith [pi_pos]⟩)

private theorem eq_of_trig_eq (a b : LinkParameter 1)
    (hc : cos a.2 = cos b.2) (hs : sin a.2 = sin b.2) : a = b := by
  apply FramedLinkDiagram.round_injective
  apply Complex.ext <;> simp [circleMap_zero_re, circleMap_zero_im, hc, hs]

private theorem equator_cases (a : LinkParameter 1) (h : sin a.2 = 0) :
    a = equator₀ ∨ a = equatorπ := by
  rcases sin_eq_zero_iff_cos_eq.mp h with hc | hc
  · exact Or.inl (eq_of_trig_eq _ _ (by simpa using hc) (by simpa using h))
  · exact Or.inr (eq_of_trig_eq _ _ (by simpa using hc) (by simpa using h))

/-- Smooth regular projection of the circle with either depth ordering. -/
def curlProjection (hr : 0 < r) : LinkProjection 1 where
  plane _ := curlPlane c r
  depth _ := curlDepth s r
  smooth_plane _ := contDiff_const.add (Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.mul (contDiff_cos.mul (contDiff_sin.comp contDiff_sin))).prodMk
      (contDiff_const.mul contDiff_sin)))
  smooth_depth _ := by unfold curlDepth; fun_prop
  periodic_plane _ t := by simp [curlPlane]
  periodic_depth _ t := by simp [curlDepth]
  regular := by
    intro i t he
    rw [deriv_curlPlane] at he
    have hz := congrArg Complex.im he
    change r * cos t = 0 at hz
    have hcos := (mul_eq_zero.mp hz).resolve_left hr.ne'
    have hx := congrArg Complex.re he
    change r * (-sin t * sin (sin t) + cos t * (cos (sin t) * cos t)) = 0 at hx
    have hsin : sin t ≠ 0 := by
      intro h
      have hn := sin_sq_add_cos_sq t
      simp [h, hcos] at hn
    exact (mul_ne_zero hr.ne' (mul_ne_zero (neg_ne_zero.mpr hsin)
      (sin_sin_ne hsin))) (by simpa [hcos] using hx)

variable {c r} (hr : 0 < r)

private theorem eq_or_equator {a b : LinkParameter 1}
    (he : (curlProjection s c r hr).projected a = (curlProjection s c r hr).projected b) :
    a = b ∨ (a = equator₀ ∨ a = equatorπ) ∧ (b = equator₀ ∨ b = equatorπ) := by
  have hi : r * sin a.2 = r * sin b.2 := add_left_cancel (congrArg Complex.im he)
  have hs := mul_left_cancel₀ hr.ne' hi
  by_cases hz : sin a.2 = 0
  · exact Or.inr ⟨equator_cases a hz, equator_cases b (hs ▸ hz)⟩
  · have h := mul_left_cancel₀ hr.ne' (add_left_cancel (congrArg Complex.re he))
    change cos a.2 * sin (sin a.2) = cos b.2 * sin (sin b.2) at h
    rw [← hs] at h
    exact Or.inl (eq_of_trig_eq a b (mul_right_cancel₀ (sin_sin_ne hz) h) hs)

private def equatorCrossing : LinkParameter 1 × LinkParameter 1 :=
  match s with
  | .positive => (equatorπ, equator₀)
  | .negative => (equator₀, equatorπ)

private theorem curl_crossings :
    (curlProjection s c r hr).crossings = {equatorCrossing s} := by
  ext ⟨a,b⟩
  constructor
  · intro h
    obtain he | ⟨ha,hb⟩ := eq_or_equator s hr (a := a) (b := b) h.1
    · subst b
      exact (lt_irrefl _ h.2).elim
    · have hd := h.2
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases s <;>
        simp_all [curlProjection, curlDepth, equatorCrossing, framing, hr.not_gt]
  · intro he
    rw [Set.mem_singleton_iff] at he
    rw [he]
    cases s <;> simp [LinkProjection.crossings, LinkProjection.projected, curlProjection,
      equatorCrossing, curlPlane, curlDepth, framing, hr]

private theorem tangentDet_equatorCrossing :
    (curlProjection s c r hr).tangentDet (equatorCrossing s).1 (equatorCrossing s).2 =
      (s.framing : ℝ) * (2 * r ^ 2) := by
  cases s <;> simp [LinkProjection.tangentDet, curlProjection, equatorCrossing,
    deriv_curlPlane, framing] <;> ring

/-- A regular diagram of the curled round circle, with the chosen unit framing. -/
def curledUnknot (s : KirbySign) (c : ℂ) (r : ℝ) (hr : 0 < r) : FramedLinkDiagram 1 where
  toLinkProjection := curlProjection s c r hr
  framing _ := s.framing
  embedded := by
    intro a b h
    have he : (curlProjection s c r hr).projected a = (curlProjection s c r hr).projected b :=
      Complex.ext (congrArg Prod.fst h) (congrArg (fun p : Space ↦ p.2.2) h)
    obtain he | ⟨ha,hb⟩ := eq_or_equator s hr he
    · exact he
    · have hd := neg_inj.mp (congrArg (fun p : Space ↦ p.2.1) h)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl |
        cases s <;> simp only [curlProjection, curlDepth, framing, Int.cast_one, Int.cast_neg,
          neg_neg, Real.cos_zero, Real.cos_pi, Real.sin_pi, Real.sin_zero, mul_one, mul_neg, one_mul,
          neg_mul] at hd <;> linarith
  double_points a b d hab he hf := by
    obtain h | ⟨ha,hb⟩ := eq_or_equator s hr he
    · exact (hab h).elim
    obtain h | ⟨_,hd⟩ := eq_or_equator s hr hf
    · exact Or.inl h.symm
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> tauto
  transverse p hp := by
    rw [curl_crossings] at hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    rw [tangentDet_equatorCrossing]
    cases s <;> simp [framing, hr.ne']
  finite_crossings := by rw [curl_crossings]; exact finite_singleton _

/-- The projection has one double point. Its two radian parameters are zero
and π, and its depth order records the sign. -/
theorem mem_crossings_curledUnknot_iff (t u : Ico (0 : ℝ) (2 * π)) :
    ((0,t),(0,u)) ∈ (s.curledUnknot c r hr).crossings ↔
      match s with
      | .positive => t.val = π ∧ u.val = 0
      | .negative => t.val = 0 ∧ u.val = π := by
  change ((0,t),(0,u)) ∈ (curlProjection s c r hr).crossings ↔ _
  rw [curl_crossings, Set.mem_singleton_iff]
  cases s <;> simp [equatorCrossing, Subtype.ext_iff]

/-- The signed self-crossing count realizes the absolute framing in the displayed plane. -/
@[simp] theorem writhe_curledUnknot (i : Fin 1) : (s.curledUnknot c r hr).writhe i = s.framing := by
  have h : (s.curledUnknot c r hr).finite_crossings.toFinset = {equatorCrossing s} := by
    ext p
    rw [Set.Finite.mem_toFinset]
    change p ∈ (s.curlProjection c r hr).crossings ↔ _
    rw [curl_crossings, Set.mem_singleton_iff, Finset.mem_singleton]
  rw [FramedLinkDiagram.writhe, FramedLinkDiagram.overcrossingSum, h, Finset.sum_singleton]
  simp only [Subsingleton.elim (equatorCrossing s).1.1 i, Subsingleton.elim (equatorCrossing s).2.1 i,
    and_self, ite_true]
  change (if 0 < (curlProjection s c r hr).tangentDet _ _ then _ else _) = _
  rw [tangentDet_equatorCrossing]
  cases s <;> simp [framing, sq_pos_of_pos hr, sq_nonneg]

end KirbySign
end
end Turaev94.KirbyCalculus
