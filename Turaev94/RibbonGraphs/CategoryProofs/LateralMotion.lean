/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Mathlib.Tactic.FunProp

/-!
# Ambient motion between lateral placements

A shear in the depth coordinate moves the two separated supports into
disjoint depth ranges. In those coordinates a single horizontal shear can
apply the two requested translations independently. Conjugating it back
gives a smooth ambient isotopy with an explicit inverse.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set Filter
open scoped ContDiff Topology

namespace LateralPlacement

private def depthShift (a : ℝ → ℝ → ℝ) (p : Space) : Space :=
  (p.1, p.2.1 + a p.1 p.2.2, p.2.2)

private def horizontalShift (f : ℝ → ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  (p.1 + t * f p.2.1 p.2.2, p.2)

private def shiftMotion (a f : ℝ → ℝ → ℝ)
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h₀ : ∀ y, f y 0 = 0) (h₁ : ∀ y, f y 1 = 0) : AmbientIsotopy := by
  let F (t : ℝ) (p : Space) :=
    depthShift (fun x z ↦ -a x z) (horizontalShift f t (depthShift a p))
  have hd (b : ℝ → ℝ → ℝ) (hb : ContDiff ℝ ∞ (Function.uncurry b)) :
      ContDiff ℝ ∞ (depthShift b) :=
    contDiff_fst.prodMk ((contDiff_snd.fst.add (hb.comp (contDiff_fst.prodMk contDiff_snd.snd))).prodMk
      contDiff_snd.snd)
  have hs : ContDiff ℝ ∞ (Function.uncurry F) := by
    have h := hd a ha
    apply (hd (fun x z ↦ -a x z) ha.neg).comp
    exact (contDiff_snd.fst.add (contDiff_fst.mul (hf.comp ((h.comp contDiff_snd).snd)))).prodMk
      (h.comp contDiff_snd).snd
  have hinv (t : ℝ) (p : Space) : F (-t) (F t p) = p := by
    rcases p with ⟨x,y,z⟩
    simp only [F, depthShift, horizontalShift, neg_mul]
    simp [add_assoc]
  refine {
    forward := Function.uncurry F
    backward := fun q ↦ F (-q.1) q.2
    smooth := hs
    smooth_inv := hs.comp (contDiff_fst.neg.prodMk contDiff_snd)
    maps_slab := fun _ _ _ h ↦ h
    inv_maps_slab := fun _ _ _ h ↦ h
    left_inv := fun t _ p _ ↦ hinv t p
    right_inv := fun t _ p _ ↦ by
      change F t (F (-t) p) = p
      simpa only [neg_neg] using hinv (-t) p
    start := fun p _ ↦ ?_
    fixed := fun t _ p hp ↦ ?_ }
  · rcases p with ⟨x,y,z⟩
    simp [Function.uncurry, F, depthShift, horizontalShift]
  · rcases p with ⟨x,y,z⟩
    obtain rfl | rfl := hp <;> simp [Function.uncurry, F, depthShift, horizontalShift, h₀, h₁]

private theorem exists_gap {K : Set Space} (hK : IsCompact K) (f : Space → ℝ)
    (hf : Continuous f) (hpos : ∀ p ∈ K, 0 < f p) :
    ∃ d > 0, ∀ p ∈ K, d < f p := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, zero_lt_one, by simp [h]⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn h hf.continuousOn
  obtain ⟨d, hd, hd'⟩ := exists_between (hpos p hp)
  exact ⟨d, hd, fun x hx ↦ hd'.trans_le (hmin hx)⟩

variable {G : RibbonSurface k l} {H : RibbonSurface k' l'}

/-- Near each input support the endpoint takes the entire starting placement to the
corresponding final shear. The ambient extensions agree on neighborhoods, so the same
identity controls the transport of all transverse vectors. -/
theorem exists_ambientIsotopy (P Q : LateralPlacement G H) :
    ∃ I : AmbientIsotopy,
      (∀ p ∈ G.support, I.endpoint ∘ lateralShift P.leftShift =ᶠ[𝓝 p] lateralShift Q.leftShift) ∧
      (∀ p ∈ H.support, I.endpoint ∘ lateralShift P.rightShift =ᶠ[𝓝 p] lateralShift Q.rightShift) := by
  let D (z : ℝ) := boundaryOffset k l z + 1/2
  have hD : ContDiff ℝ ∞ D := (contDiff_boundaryOffset k l).add contDiff_const
  have gap (R : LateralPlacement G H) : ∃ d > 0, ∀ p ∈ H.support,
      d < (lateralShift R.rightShift p).1 - D p.2.2 :=
    exists_gap H.isCompact _ ((contDiff_lateralShift R.right_smooth).fst.sub
      (hD.comp contDiff_snd.snd)).continuous (fun p hp ↦ sub_pos.mpr (R.right_side p hp))
  obtain ⟨d, hd, hdP⟩ := gap P
  obtain ⟨d', hd', hdQ⟩ := gap Q
  let δ := min d d'
  have hδ : 0 < δ := lt_min hd hd'
  let y (p : Space) := p.2.1
  have hy : Continuous y := continuous_fst.comp continuous_snd
  obtain ⟨m, hm⟩ := G.isCompact.bddAbove_image hy.continuousOn
  obtain ⟨n, hn⟩ := H.isCompact.bddBelow_image hy.continuousOn
  let a (x z : ℝ) := -(m+1) + (m+3-n) * Real.smoothTransition ((x-D z)/δ)
  let dl (z : ℝ) := Q.leftShift z - P.leftShift z
  let dr (z : ℝ) := Q.rightShift z - P.rightShift z
  let f (y z : ℝ) := dl z + (dr z - dl z) * Real.smoothTransition y
  have hdl : ContDiff ℝ ∞ dl := Q.left_smooth.sub P.left_smooth
  have hdr : ContDiff ℝ ∞ dr := Q.right_smooth.sub P.right_smooth
  have ha : ContDiff ℝ ∞ (Function.uncurry a) := by dsimp [a, Function.uncurry]; fun_prop
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by dsimp [f, Function.uncurry]; fun_prop
  have f_bound (z : ℝ) (h : Q.leftShift z = P.leftShift z ∧ Q.rightShift z = P.rightShift z)
      (y : ℝ) : f y z = 0 := by simp [f, dl, dr, h.1, h.2]
  obtain ⟨p₀,p₁,p₂,p₃⟩ := P.boundary_shears
  obtain ⟨q₀,q₁,q₂,q₃⟩ := Q.boundary_shears
  let I := shiftMotion a f ha hf (f_bound 0 ⟨q₀.trans p₀.symm,q₂.trans p₂.symm⟩)
    (f_bound 1 ⟨q₁.trans p₁.symm,q₃.trans p₃.symm⟩)
  refine ⟨I, ?_, ?_⟩
  · intro p hp
    have left (R : LateralPlacement G H) :
        ∀ᶠ w in 𝓝 p, (lateralShift R.leftShift w).1 < D w.2.2 :=
      ((contDiff_lateralShift R.left_smooth).fst.continuous.continuousAt).eventually_lt
        (hD.comp contDiff_snd.snd).continuous.continuousAt (R.left_side p hp)
    have hpy : y p ≤ m := hm (mem_image_of_mem y hp)
    filter_upwards [left P, left Q, hy.continuousAt.eventually_lt continuousAt_const
      (show y p < m+1 by linarith)] with w hP hQ hY
    change w.1 + P.leftShift w.2.2 < D w.2.2 at hP
    change w.1 + Q.leftShift w.2.2 < D w.2.2 at hQ
    have tag (x z : ℝ) (hx : x < D z) : a x z = -(m+1) := by
      simp [a, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hx.le) hδ.le)]
    have fy : f (w.2.1 + -(m+1)) w.2.2 = dl w.2.2 := by
      simp only [f, mul_zero, add_zero, Real.smoothTransition.zero_of_nonpos (show w.2.1 + -(m+1) ≤ 0 by change w.2.1 < m+1 at hY; linarith)]
    change depthShift (fun x z ↦ -a x z) (horizontalShift f 1 (depthShift a (lateralShift P.leftShift w))) = _
    have hx : w.1 + P.leftShift w.2.2 + dl w.2.2 = w.1 + Q.leftShift w.2.2 := by
      dsimp only [dl]
      abel
    simp only [depthShift, horizontalShift, lateralShift, tag _ _ hP, fy, one_mul, hx, tag _ _ hQ]
    simp [add_assoc]
  · intro p hp
    have right (R : LateralPlacement G H) (h : δ < (lateralShift R.rightShift p).1 - D p.2.2) :
        ∀ᶠ w in 𝓝 p, δ < (lateralShift R.rightShift w).1 - D w.2.2 :=
      continuousAt_const.eventually_lt ((contDiff_lateralShift R.right_smooth).fst.sub
        (hD.comp contDiff_snd.snd)).continuous.continuousAt h
    have hpy : n ≤ y p := hn (mem_image_of_mem y hp)
    filter_upwards [right P ((min_le_left ..).trans_lt (hdP p hp)),
      right Q ((min_le_right ..).trans_lt (hdQ p hp)),
      continuousAt_const.eventually_lt hy.continuousAt (show n-1 < y p by linarith)]
      with w hP hQ hY
    change δ < w.1 + P.rightShift w.2.2 - D w.2.2 at hP
    change δ < w.1 + Q.rightShift w.2.2 - D w.2.2 at hQ
    have tag (x z : ℝ) (hx : δ < x - D z) : a x z = 2-n := by
      dsimp only [a]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hx.le)]
      ring
    have fy : f (w.2.1 + (2-n)) w.2.2 = dr w.2.2 := by
      dsimp only [f]
      rw [Real.smoothTransition.one_of_one_le (show 1 ≤ w.2.1 + (2-n) by change n-1 < w.2.1 at hY; linarith)]
      ring
    change depthShift (fun x z ↦ -a x z) (horizontalShift f 1 (depthShift a (lateralShift P.rightShift w))) = _
    have hx : w.1 + P.rightShift w.2.2 + dr w.2.2 = w.1 + Q.rightShift w.2.2 := by
      dsimp only [dr]
      abel
    simp only [depthShift, horizontalShift, lateralShift, tag _ _ hP, fy, one_mul, hx, tag _ _ hQ]
    simp [add_assoc]

end LateralPlacement

end Turaev94.RibbonGraphs
