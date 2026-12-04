/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeometricModels
public import Turaev94.RibbonGraphs.Soundness.YangBaxterMotion
import Turaev94.RibbonGraphs.Soundness.CrossingDepth
import Turaev94.RibbonGraphs.JuxtaposedSurface

/-!
# A juxtaposed crossing at three prescribed depths

Translate the crossing pair together in depth, and translate the ordinary
band independently on the other side of their separating plane. The relative
depth of the crossing pair determines its crossing sign.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint.Exchange

open Set CategoryTheory LateralPlacement RibbonWord SignedColor
open scoped ContDiff

noncomputable section

def first (right : Bool) : Fin 3 := if right then 1 else 0
def second (right : Bool) : Fin 3 := if right then 2 else 1
def ordinary (right : Bool) : Fin 3 := if right then 0 else 2

def delta (right : Bool) (i : Fin 3) : ℝ :=
  if i = first right then 1 else if i = second right then -1 else 0

/-- Full parameter square of one strip in slot order at its lower boundary. -/
def blockChart (right : Bool) (h : Fin 3 → ℝ) (i : Fin 3) (u z : ℝ) : Space :=
  let t := crossingTime z
  (i.val + 9/10 + delta right i*t + u/5,h i*(t*(1-t)),z)

private def before (right : Bool) (h : Fin 3 → ℝ) (i : Fin 3) (u z : ℝ) :=
  blockChart right (fun j ↦ if j = second right then h (second right)-h (first right) else 0) i u z

private def threshold (right : Bool) : ℝ := if right then 1 else 2

private def weight (right : Bool) (h : Fin 3 → ℝ) (x : ℝ) :=
  let a := if right then h (ordinary right) else h (first right)
  let b := if right then h (first right) else h (ordinary right)
  a + (b-a)*Real.smoothTransition (2*(x-threshold right)-1/2)

private def blockMotion (right : Bool) (h : Fin 3 → ℝ) : DepthTranslation where
  offset p := weight right h p.1 * (crossingTime p.2 * (1-crossingTime p.2))
  smooth := by
    have ht := contDiff_crossingTime
    unfold weight
    fun_prop
  collars := by
    refine ⟨1/4,by norm_num,fun x z hz ↦ ?_⟩
    rcases hz with lo|hi
    · simp [crossingTime_bottom lo.le]
    · simp [crossingTime_top (by linarith : 3/4 ≤ z)]

private theorem motion_chart (right : Bool) (h : Fin 3 → ℝ) (i : Fin 3) (u z : ℝ)
    (hu : u ∈ Icc 0 1) :
    (blockMotion right h).isotopy.endpoint (before right h i u z) = blockChart right h i u z := by
  have ht₀ : 0 ≤ crossingTime z := Real.smoothTransition.nonneg _
  have ht₁ : crossingTime z ≤ 1 := Real.smoothTransition.le_one _
  cases right <;> fin_cases i
  all_goals
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change _ + 1 * (weight _ h _ * _) = _
    norm_num [before,blockChart,delta,first,second,ordinary,weight,threshold,picture]
    first
    | solve | left; right; linarith only [hu.1,hu.2,ht₀,ht₁]
    | rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hu.1,hu.2,ht₀,ht₁])]
    | rw [Real.smoothTransition.one_of_one_le (by linarith only [hu.1,hu.2,ht₀,ht₁])]
  all_goals first | (left; ring) | ring

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

theorem vertical_bounds (a : SignedColor C) (p : Space)
    (hp : p ∈ (verticalTangle [a]).val.surface.support) : 1/2 < p.1 ∧ p.1 < 1+1/2 := by
  obtain ⟨⟨i,hi⟩,_⟩ := (mem_verticalPieces _ p).mp hp
  simpa using standardInterval_bounds i hi

private theorem crossing_bounds (a b : SignedColor C) (d : ℝ) (hd : d ≠ 0) (p : Space)
    (hp : p ∈ (crossingTangle d hd a b).val.surface.support) : 1/2 < p.1 ∧ p.1 < 2+1/2 := by
  obtain ⟨i,⟨⟨u,z⟩,hu,rfl⟩⟩ := (mem_crossingPieces _ _ _).mp hp
  have ht₀ : 0 ≤ crossingTime z := Real.smoothTransition.nonneg _
  have ht₁ : crossingTime z ≤ 1 := Real.smoothTransition.le_one _
  change 1/2 < (shiftedParam i _ _ (u,z)).1 ∧ (shiftedParam i _ _ (u,z)).1 < _
  rw [shiftedParam_apply]
  fin_cases i <;> norm_num [crossingHorizontal] <;> constructor <;> linarith [hu.1.1,hu.1.2]

/-- Constant horizontal shifts for diagrams that fit within their boundary slots. -/
def placement {k m : ℕ} {G : RibbonSurface k k} {H : RibbonSurface m m}
    (lo : ∀ p ∈ G.support, p.1 < k+1/2) (hi : ∀ p ∈ H.support, 1/2 < p.1) :
    LateralPlacement G H where
  leftShift _ := 0
  rightShift _ := k
  left_smooth := contDiff_const
  right_smooth := contDiff_const
  collars := ⟨1,zero_lt_one,fun _ _ ↦ ⟨rfl,rfl⟩,fun _ _ ↦ ⟨rfl,rfl⟩⟩
  left_side p hp := by simpa [lateralShift,boundaryOffset,mul_sub] using lo p hp
  right_side p hp := by
    simp [lateralShift,boundaryOffset,mul_sub]
    linarith [hi p hp]

private def leftPlace (a b c : SignedColor C) (d : ℝ) (hd : d ≠ 0) : LateralPlacement
    (crossingTangle d hd a b).val.surface (verticalTangle [c]).val.surface :=
  placement (fun p hp ↦ (crossing_bounds a b d hd p hp).2) (fun p hp ↦ (vertical_bounds c p hp).1)

private def rightPlace (a b c : SignedColor C) (d : ℝ) (hd : d ≠ 0) : LateralPlacement
    (verticalTangle [a]).val.surface (crossingTangle d hd b c).val.surface :=
  placement (fun p hp ↦ by simpa using (vertical_bounds a p hp).2) (fun p hp ↦ (crossing_bounds b c d hd p hp).1)

variable (U V W : C)

def outputs : Bool → List (SignedColor C)
  | false => [down V,down U,down W]
  | true => [down U,down W,down V]

/-- One of the two standard ways to pad a positive crossing with a single identity. -/
def blockWord : (right : Bool) → RibbonWord [down U,down V,down W] (outputs U V W right)
  | false => (xCross .pos U V).tensor (.id [down W])
  | true => (RibbonWord.id [down U]).tensor (xCross .pos V W)

private def flatBlock (d : ℝ) (hd : d ≠ 0) :
    (right : Bool) → ColoredRibbonSurface C [down U,down V,down W] (outputs U V W right)
  | false => (leftPlace (down U) (down V) (down W) d hd).coloredSurface
  | true => (rightPlace (down U) (down V) (down W) d hd).coloredSurface

private theorem flat_model {d : ℝ} (hd : 0 < d) (right : Bool) :
    GeometricModel (blockWord U V W right) (flatBlock U V W d hd.ne' right) := by
  have cross (A B : C) : GeometricModel (xCross .pos A B) (crossingTangle d hd.ne' (down A) (down B)).val :=
    .isotopy (.generator _) (Crossing.ambientIsotopic_of_depth_ratio_pos (d := 1)
      (hd := one_ne_zero) (by simpa using hd) _ _)
  cases right
  · exact .tensor (cross U V) (.vertical _) ⟨(leftPlace _ _ _ _ _).juxtaposition⟩
  · exact .tensor (.vertical _) (cross V W) ⟨(rightPlace _ _ _ _ _).juxtaposition⟩

private theorem flat_chart (right : Bool) (h : Fin 3 → ℝ)
    (hd : h (first right) < h (second right)) :
    let d := h (second right)-h (first right)
    let G := flatBlock U V W d (sub_pos.mpr hd).ne' right
    ∃ e : Fin 3 ≃ Fin G.surface.bands, ∀ i, G.bandColor (e i) = ![U,V,W] i ∧
      (G.surface.band (e i)).start = .top ∧
      ∀ u z, ((G.surface.band (e i)).param (u,z)) = before right h i u z := by
  cases right <;> refine ⟨Equiv.refl _,?_⟩ <;> intro i <;> fin_cases i
  all_goals refine ⟨rfl,rfl,fun u z ↦ ?_⟩
  · change lateralShift (fun _ ↦ 0) (shiftedParam (0 : Fin 2) (crossingHorizontal 0) (crossingDepth _ 0) (u,z)) = _
    rw [shiftedParam_apply]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> norm_num [before,blockChart,delta,first,second,
      lateralShift,crossingDepth,crossingHorizontal]
    ring
  · change lateralShift (fun _ ↦ 0) (shiftedParam (1 : Fin 2) (crossingHorizontal 1) (crossingDepth _ 1) (u,z)) = _
    rw [shiftedParam_apply]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> norm_num [before,blockChart,delta,first,second,
      lateralShift,crossingDepth,crossingHorizontal] <;> ring
  · change lateralShift (fun _ ↦ 2) (rectangleParam (0 : Fin 1) (u,z)) = _
    rw [rectangleParam_apply]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> norm_num [before,blockChart,delta,first,second,
      lateralShift,crossingDepth,crossingHorizontal]
    ring
  · change lateralShift (fun _ ↦ 0) (rectangleParam (0 : Fin 1) (u,z)) = _
    rw [rectangleParam_apply]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> norm_num [before,blockChart,delta,first,second,
      lateralShift,crossingDepth,crossingHorizontal]
  · change lateralShift (fun _ ↦ ((1 : ℕ) : ℝ)) (shiftedParam (0 : Fin 2) (crossingHorizontal 0) (crossingDepth _ 0) (u,z)) = _
    rw [shiftedParam_apply]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> norm_num [before,blockChart,delta,first,second,
      lateralShift,crossingDepth,crossingHorizontal]
    ring
  · change lateralShift (fun _ ↦ ((1 : ℕ) : ℝ)) (shiftedParam (1 : Fin 2) (crossingHorizontal 1) (crossingDepth _ 1) (u,z)) = _
    rw [shiftedParam_apply]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> norm_num [before,blockChart,delta,first,second,
      lateralShift,crossingDepth,crossingHorizontal] <;> ring

/-- Compare each full rescaled strip with the corresponding standard juxtaposition.
The band equivalence is indexed in bottom slot order. -/
theorem geometricModel_block (right : Bool) (h : Fin 3 → ℝ) (hd : h (first right) < h (second right))
    {G : ColoredRibbonSurface C [down U,down V,down W] (outputs U V W right)}
    (e : Fin 3 ≃ Fin G.surface.bands) (annuli : G.surface.annuli = 0) (coupons : G.surface.coupons = 0)
    (colors : ∀ i, G.bandColor (e i) = ![U,V,W] i) (dirs : ∀ i, (G.surface.band (e i)).start = .top)
    (charts : ∀ i u z, (u,z) ∈ unitSquare → (G.surface.band (e i)).param (u,z) = blockChart right h i u z) :
    GeometricModel (blockWord U V W right) G := by
  let d := h (second right)-h (first right)
  let pos : 0 < d := sub_pos.mpr hd
  let P := flatBlock U V W d pos.ne' right
  obtain ⟨p,hp⟩ := flat_chart U V W right h hd
  have ha : P.surface.annuli = 0 := by cases right <;> rfl
  have hc : P.surface.coupons = 0 := by cases right <;> rfl
  refine .isotopy (flat_model U V W pos right) (BraidStrips.ambientIsotopic_of_band_charts
    (G := P) (H := G) (blockMotion right h).isotopy (p.symm.trans e) ha hc annuli coupons ?_ ?_ ?_)
  · intro j
    obtain ⟨i,rfl⟩ := p.surjective j
    simpa only [Equiv.trans_apply,p.symm_apply_apply] using (hp i).1.trans (colors i).symm
  · intro j
    obtain ⟨i,rfl⟩ := p.surjective j
    simpa only [Equiv.trans_apply,p.symm_apply_apply] using (hp i).2.1.trans (dirs i).symm
  · intro j
    obtain ⟨i,rfl⟩ := p.surjective j
    intro ⟨u,z⟩ hz
    simp only [Function.comp_apply,Equiv.trans_apply,p.symm_apply_apply]
    rw [(hp i).2.2,charts i u z hz]
    exact motion_chart right h i u z hz.1

end

end Turaev94.RibbonGraphs.TriplePoint.Exchange
