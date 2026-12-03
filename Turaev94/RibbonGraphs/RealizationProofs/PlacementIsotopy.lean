/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Ambient isotopy between two lateral placements

First translate the right-hand component in depth. A shear in the horizontal coordinate
can then translate the two depth ranges independently. Conjugating this shear by the
depth translation fixes the boundary planes throughout the motion. At its endpoint the
map agrees on a neighborhood of each component with the prescribed change in placement.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.LateralPlacement

open Set Filter
open scoped Topology ContDiff

noncomputable section

/-- Translation in depth, depending only on the picture coordinates. -/
def depthShift (b : ℝ × ℝ → ℝ) (p : Space) : Space := (p.1, p.2.1 + b (p.1,p.2.2), p.2.2)

def across (a : ℝ × ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  (p.1 + t*a p.2, p.2)

theorem depthShift_inv (b : ℝ × ℝ → ℝ) (p : Space) :
    depthShift (-b) (depthShift b p) = p := by simp [depthShift]

theorem across_inv (a : ℝ × ℝ → ℝ) (t : ℝ) (p : Space) :
    across a (-t) (across a t p) = p := by simp [across]

@[fun_prop] theorem contDiff_depthShift {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (depthShift b) := by unfold depthShift; fun_prop

@[fun_prop] theorem contDiff_across {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun p : ℝ × Space ↦ across a p.1 p.2) := by unfold across; fun_prop

/-- Conjugate a horizontal shear by a static depth translation. -/
def shearIsotopy (b a : ℝ × ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a)
    (h₀ : ∀ y, a (y,0) = 0) (h₁ : ∀ y, a (y,1) = 0) : AmbientIsotopy where
  forward p := depthShift (-b) (across a p.1 (depthShift b p.2))
  backward p := depthShift (-b) (across a (-p.1) (depthShift b p.2))
  smooth := (contDiff_depthShift hb.neg).comp ((contDiff_across ha).comp
    (contDiff_fst.prodMk ((contDiff_depthShift hb).comp contDiff_snd)))
  smooth_inv := (contDiff_depthShift hb.neg).comp ((contDiff_across ha).comp
    (contDiff_fst.neg.prodMk ((contDiff_depthShift hb).comp contDiff_snd)))
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv t _ p _ := by
    have h (x : Space) : depthShift b (depthShift (-b) x) = x := by simpa using depthShift_inv (-b) x
    rw [h, across_inv, depthShift_inv]
  right_inv t _ p _ := by
    have h (x : Space) : depthShift b (depthShift (-b) x) = x := by simpa using depthShift_inv (-b) x
    rw [h, show ∀ x, across a t (across a (-t) x) = x from fun x ↦ by simpa using across_inv a (-t) x,
      depthShift_inv]
  start p _ := by
    rw [show across a 0 (depthShift b p) = depthShift b p by simp [across], depthShift_inv]
  fixed t _ p hp := by
    have h : a (depthShift b p).2 = 0 := by
      change a (_, p.2.2) = 0
      rcases hp with h | h
      · rw [h]; exact h₀ _
      · rw [h]; exact h₁ _
    rw [show across a t (depthShift b p) = depthShift b p by simp [across, h], depthShift_inv]

private theorem endpoint_eq_shift {b a : ℝ × ℝ → ℝ} (hb ha h₀ h₁) (v : ℝ → ℝ) (p : Space)
    (hslide : a (depthShift b p).2 = v p.2.2)
    (hdepth : b ((lateralShift v p).1, p.2.2) = b (p.1,p.2.2)) :
    (shearIsotopy b a hb ha h₀ h₁).endpoint p = lateralShift v p := by
  change depthShift (-b) (across a 1 (depthShift b p)) = _
  change a (p.2.1 + b (p.1,p.2.2),p.2.2) = v p.2.2 at hslide
  simp only [across, one_mul, depthShift, Pi.neg_apply, lateralShift] at hdepth ⊢
  rw [hslide]
  rw [hdepth]
  simp

variable {k l m n : ℕ} {G : RibbonSurface k l} {H : RibbonSurface m n}

private def gap (k l : ℕ) (p : ℝ × ℝ) := p.1 - (boundaryOffset k l p.2 + 1/2)

private theorem gap_smooth : ContDiff ℝ ∞ (gap k l) :=
  contDiff_fst.sub (((contDiff_boundaryOffset k l).comp contDiff_snd).add contDiff_const)

private theorem right_margin (P : LateralPlacement G H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ H.support, δ ≤ gap k l ((lateralShift P.rightShift p).1, p.2.2) := by
  apply H.isCompact.exists_forall_le'
  · exact (gap_smooth.continuous.comp
      ((continuous_fst.comp (contDiff_lateralShift P.right_smooth).continuous).prodMk
        (continuous_snd.comp continuous_snd))).continuousOn
  · intro p hp
    exact sub_pos.mpr (P.right_side p hp)

theorem shifts_eq_on_boundary (P Q : LateralPlacement G H) {z : ℝ} (hz : z = 0 ∨ z = 1) :
    Q.leftShift z - P.leftShift z = 0 ∧ Q.rightShift z - P.rightShift z = 0 := by
  obtain ⟨δ,hδ,p₀,p₁⟩ := P.collars
  obtain ⟨ε,hε,q₀,q₁⟩ := Q.collars
  rcases hz with rfl | rfl
  · obtain ⟨hl, hr⟩ := p₀ 0 ⟨le_rfl,hδ.le⟩
    obtain ⟨hl',hr'⟩ := q₀ 0 ⟨le_rfl,hε.le⟩
    rw [hl,hr,hl',hr']; simp
  · obtain ⟨hl, hr⟩ := p₁ 1 ⟨by linarith,le_rfl⟩
    obtain ⟨hl',hr'⟩ := q₁ 1 ⟨by linarith,le_rfl⟩
    rw [hl,hr,hl',hr']; simp

/-- A boundary-fixing isotopy whose terminal diffeomorphism is locally the required shear
on each placed component. Germ equality includes the differentials on the edges of patches. -/
theorem exists_isotopy (P Q : LateralPlacement G H) :
    ∃ I : AmbientIsotopy,
      (∀ p ∈ G.support, I.endpoint =ᶠ[𝓝 (lateralShift P.leftShift p)]
        lateralShift (Q.leftShift - P.leftShift)) ∧
      (∀ p ∈ H.support, I.endpoint =ᶠ[𝓝 (lateralShift P.rightShift p)]
        lateralShift (Q.rightShift - P.rightShift)) := by
  obtain ⟨δ,hδ,hP⟩ := right_margin P
  obtain ⟨ε,hε,hQ⟩ := right_margin Q
  let r := min δ ε / 2
  have hr : 0 < r := half_pos (lt_min hδ hε)
  obtain ⟨U,hU⟩ := G.isCompact.bddAbove_image (f := fun p : Space ↦ p.2.1)
    (continuous_fst.comp continuous_snd).continuousOn
  obtain ⟨L,hL⟩ := H.isCompact.bddBelow_image (f := fun p : Space ↦ p.2.1)
    (continuous_fst.comp continuous_snd).continuousOn
  let M := U-L+3
  let b := fun xz : ℝ × ℝ ↦ M * Real.smoothTransition (gap k l xz / r)
  let dl := Q.leftShift - P.leftShift
  let dr := Q.rightShift - P.rightShift
  let a := fun yz : ℝ × ℝ ↦ dl yz.2 + Real.smoothTransition (yz.1-(U+1)) * (dr yz.2 - dl yz.2)
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (gap_smooth.div_const _))
  have hdl : ContDiff ℝ ∞ dl := Q.left_smooth.sub P.left_smooth
  have hdr : ContDiff ℝ ∞ dr := Q.right_smooth.sub P.right_smooth
  have ha : ContDiff ℝ ∞ a := by dsimp [a]; fun_prop
  have hbound (z : ℝ) (hz : z = 0 ∨ z = 1) (y : ℝ) : a (y,z) = 0 := by
    obtain ⟨hl,hr⟩ := shifts_eq_on_boundary P Q hz
    simp [a, dl, dr, hl, hr]
  let I := shearIsotopy b a hb ha (hbound 0 (.inl rfl)) (hbound 1 (.inr rfl))
  let g (q : Space) : ℝ := gap k l (q.1,q.2.2)
  have hg : Continuous g := gap_smooth.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hy : Continuous (fun p : Space ↦ p.2.1) := continuous_fst.comp continuous_snd
  have compose (v w : ℝ → ℝ) (p : Space) :
      lateralShift (w-v) (lateralShift v p) = lateralShift w p := by simp [lateralShift]
  refine ⟨I, ?_, ?_⟩
  case refine_1 =>
    intro p hp
    let x := lateralShift P.leftShift p
    have hleft (R : LateralPlacement G H) : g (lateralShift R.leftShift p) < 0 :=
      sub_neg.mpr (R.left_side p hp)
    have h₁ : g x < 0 := hleft P
    have h₂ : g (lateralShift dl x) < 0 := by rw [show lateralShift dl x = _ from compose ..]; exact hleft Q
    have h₃ : x.2.1 < U+1 := (hU (mem_image_of_mem _ hp)).trans_lt (lt_add_one U)
    filter_upwards [hg.continuousAt.eventually_lt continuousAt_const h₁,
      (hg.comp (contDiff_lateralShift hdl).continuous).continuousAt.eventually_lt continuousAt_const h₂,
      hy.continuousAt.eventually_lt continuousAt_const h₃] with q he he' hq
    have low (v : Space) (h : g v < 0) : b (v.1,v.2.2) = 0 := by
      change M * Real.smoothTransition (g v / r) = 0
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le hr.le), mul_zero]
    apply endpoint_eq_shift (b := b) (a := a) hb ha _ _
    · change dl q.2.2 + Real.smoothTransition (q.2.1 + b (q.1,q.2.2) - (U+1)) * (dr q.2.2 - dl q.2.2) = dl q.2.2
      rw [low q he, add_zero, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq.le), zero_mul, add_zero]
    · exact (low _ he').trans (low _ he).symm
  case refine_2 =>
    intro p hp
    let x := lateralShift P.rightShift p
    have h₁ : r < g x := (half_lt_self (lt_min hδ hε)).trans_le ((min_le_left ..).trans (hP p hp))
    have h₂ : r < g (lateralShift dr x) := by
      rw [show lateralShift dr x = _ from compose ..]
      exact (half_lt_self (lt_min hδ hε)).trans_le ((min_le_right ..).trans (hQ p hp))
    have h₃ : U+2-M < x.2.1 := by
      have hy' := hL (mem_image_of_mem _ hp)
      change U+2-(U-L+3) < p.2.1
      linarith
    filter_upwards [continuousAt_const.eventually_lt hg.continuousAt h₁,
      continuousAt_const.eventually_lt (hg.comp (contDiff_lateralShift hdr).continuous).continuousAt h₂,
      continuousAt_const.eventually_lt hy.continuousAt h₃] with q he he' hq
    have high (v : Space) (h : r < g v) : b (v.1,v.2.2) = M := by
      change M * Real.smoothTransition (g v / r) = M
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hr).mpr h.le), mul_one]
    apply endpoint_eq_shift (b := b) (a := a) hb ha _ _
    · change dl q.2.2 + Real.smoothTransition (q.2.1 + b (q.1,q.2.2) - (U+1)) * (dr q.2.2 - dl q.2.2) = dr q.2.2
      rw [high q he, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      ring
    · exact (high _ he').trans (high _ he).symm

end

end Turaev94.RibbonGraphs.LateralPlacement
