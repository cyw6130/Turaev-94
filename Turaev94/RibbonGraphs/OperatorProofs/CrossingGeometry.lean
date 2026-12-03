/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The double point of the elementary crossing

Both cores are graphs over height. They meet in projection precisely at half height,
where their horizontal slopes are four and minus four. The depth of the initially
right-hand band there is one quarter of the prescribed depth parameter.
-/

@[expose] public section

namespace Turaev94.OperatorProofs

open RibbonGraphs CategoryTheory Set StandardProjection

theorem crossingTime_eq_half_iff (z : ℝ) : crossingTime z = 1/2 ↔ z = 1/2 := by
  let x := 2*z-1/2
  change Real.smoothTransition x = 1/2 ↔ _
  rw [Real.smoothTransition, div_eq_iff (Real.smoothTransition.pos_denom x).ne']
  constructor
  · intro h
    have eq : expNegInvGlue x = expNegInvGlue (1-x) := by linarith
    have hx : 0 < expNegInvGlue x := by linarith [Real.smoothTransition.pos_denom x]
    have hy : 0 < expNegInvGlue (1-x) := eq ▸ hx
    have pos (a : ℝ) (ha : 0 < expNegInvGlue a) : 0 < a := by
      by_contra! hn
      exact ha.ne' (expNegInvGlue.zero_of_nonpos hn)
    simp only [expNegInvGlue, ite_eq_right (pos x hx).not_ge, ite_eq_right (pos (1-x) hy).not_ge,
      Real.exp_eq_exp, neg_inj, inv_inj] at eq
    dsimp [x] at eq
    linarith
  · rintro rfl
    norm_num [x]
    ring

theorem hasDerivAt_crossingTime_half : HasDerivAt crossingTime 4 (1/2) := by
  let c := expNegInvGlue (1/2)
  have hc : c ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ) < 1/2)).ne'
  have h : HasDerivAt expNegInvGlue (4*c) (1/2) := by
    have h₁ := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) (1/2)
    have h₂ : HasDerivAt expNegInvGlue (2^2*c) (1/2) := by simpa [c] using h₁
    norm_num at h₂ ⊢
    exact h₂
  have h' : HasDerivAt (fun x : ℝ ↦ 1-x) (-1) (1/2) := by
    simpa only [id_eq] using (hasDerivAt_id (1/2 : ℝ)).const_sub 1
  have href : HasDerivAt (fun x : ℝ ↦ expNegInvGlue (1-x)) (- (4*c)) (1/2) := by
    have hmid : (1 : ℝ) - 1/2 = 1/2 := by norm_num
    have hd : HasDerivAt expNegInvGlue (4*c) (1 - 1/2) := by rw [hmid]; exact h
    simpa only [Function.comp_def, mul_neg_one] using hd.comp (1/2) h'
  have hs : HasDerivAt Real.smoothTransition 2 (1/2) := by
    have hd := h.div (h.add href) (Real.smoothTransition.pos_denom _).ne'
    convert hd using 1
    · rfl
    change (2 : ℝ) = (4*c*(c + expNegInvGlue (1-1/2)) -
      c*(4*c + -(4*c))) / (c + expNegInvGlue (1-1/2))^2
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
    change 2 = (4*c*(c+c)-c*(4*c + -(4*c)))/(c+c)^2
    field_simp
    ring
  have ht : HasDerivAt (fun z : ℝ ↦ 2*z-1/2) 2 (1/2) := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id (1/2 : ℝ)).const_mul 2).sub_const (1/2))
  have hmid : (2:ℝ)*(1/2)-1/2 = 1/2 := by norm_num
  have hs' : HasDerivAt Real.smoothTransition 2 (2*(1/2)-1/2) := by rw [hmid]; exact hs
  have result := hs'.comp (h := fun z : ℝ ↦ 2*z-1/2) (1/2) ht
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at result
  exact result

namespace Crossing

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (d : ℝ) (hd : d ≠ 0) (a b : SignedColor C)


/-- The spatial core point on a specified band at the level of the crossing. -/
def center (i : Fin 2) : (crossingTangle d hd a b).val.surface.CorePoint := ⟨.inl i, 1/2, by
  change (1/2 : ℝ) ∈ Icc 0 1
  norm_num⟩

theorem projectedCore_eq (i : Fin 2) (z : ℝ) :
    (crossingTangle d hd a b).val.surface.projectedCore (.inl i) z = (i.val + 1 + crossingHorizontal i z, z) := by
  change picture (shiftedParam _ _ _ (1/2, z)) = _
  rw [shiftedParam_apply]
  apply Prod.ext
  · change _ - 1/10 + (1/2)/5 + _ = _
    ring
  · rfl

theorem tangent_eq (i : Fin 2) (z : {x : ℝ // x ∈ Icc 0 1}) :
    (crossingTangle d hd a b).val.surface.tangent ⟨.inl i, z⟩ = (deriv (crossingHorizontal i) z.val, 1) := by
  change deriv ((crossingTangle d hd a b).val.surface.projectedCore (.inl i)) z.val = _
  rw [funext (projectedCore_eq d hd a b i)]
  exact ((((contDiff_crossingHorizontal i).differentiable (by decide) z.val).hasDerivAt.const_add
    ((i.val : ℝ) + 1)).prodMk (hasDerivAt_id z.val)).deriv

theorem tangent_center (i : Fin 2) :
    (crossingTangle d hd a b).val.surface.tangent (center d hd a b i) = (if i = 0 then 4 else -4, 1) := by
  erw [center, tangent_eq d hd a b i]
  by_cases hi : i = 0
  · rw [show crossingHorizontal i = crossingTime from funext fun _ ↦ ite_eq_left hi,
      hasDerivAt_crossingTime_half.deriv, ite_eq_left hi]
  · rw [show crossingHorizontal i = -crossingTime from funext fun _ ↦ ite_eq_right hi,
      hasDerivAt_crossingTime_half.neg.deriv, ite_eq_right hi]

theorem location_center (i : Fin 2) :
    (crossingTangle d hd a b).val.surface.location (center d hd a b i) = (3/2, 1/2) := by
  change (crossingTangle d hd a b).val.surface.projectedCore (.inl i) (1/2) = _
  rw [projectedCore_eq]
  fin_cases i <;> norm_num [crossingHorizontal, (crossingTime_eq_half_iff _).2 rfl]

theorem depth_center (i : Fin 2) :
    (crossingTangle d hd a b).val.surface.depthCoord (center d hd a b i) = if i = 0 then 0 else d/4 := by
  change (shiftedParam _ _ _ (1/2, 1/2)).2.1 = _
  rw [shiftedParam_apply]
  change crossingDepth d i (1/2) = _
  rw [crossingDepth, (crossingTime_eq_half_iff _).2 rfl]
  split <;> ring

/-- Distinct parameters over the same picture point must be the two centers. -/
theorem eq_centers_of_location_eq {p q : (crossingTangle d hd a b).val.surface.CorePoint} (ne : p ≠ q)
    (eq : (crossingTangle d hd a b).val.surface.location p = (crossingTangle d hd a b).val.surface.location q) :
    (p = center d hd a b 0 ∧ q = center d hd a b 1) ∨
    (p = center d hd a b 1 ∧ q = center d hd a b 0) := by
  obtain ⟨i | x, z⟩ := p
  · obtain ⟨j | y, w⟩ := q
    · change (crossingTangle d hd a b).val.surface.projectedCore (.inl i) _ = (crossingTangle d hd a b).val.surface.projectedCore (.inl j) _ at eq
      erw [projectedCore_eq d hd a b i, projectedCore_eq d hd a b j] at eq
      have hz : z.val = w.val := congrArg Prod.snd eq
      change {x : ℝ // x ∈ Icc 0 1} at z w
      obtain rfl : z = w := Subtype.ext hz
      have hi : i ≠ j := by rintro rfl; exact ne rfl
      have hx := congrArg Prod.fst eq
      change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> try exact (hi rfl).elim
      all_goals
        norm_num [crossingHorizontal] at hx
        have hz' : z.val = 1/2 := (crossingTime_eq_half_iff _).1 (by linarith)
        have he : z = (⟨1/2, by norm_num⟩ : {x : ℝ // x ∈ Icc 0 1}) := Subtype.ext hz'
        subst z
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    · exact y.elim0
  · exact x.elim0

end

end Crossing

end Turaev94.OperatorProofs
