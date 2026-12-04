/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.TriplePoint
public import Turaev94.RibbonGraphs.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The three double points of a resolved triple crossing

For either choice of the middle strand's displacement, every pair of cores
crosses once. All three crossings lie inside the affine part of the charts.
Their height order reverses when the middle strand passes the double point.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint

open CategoryTheory Set Filter
open scoped Topology

noncomputable section

/-- Positive displacement puts the right-hand crossing first. -/
def bias (r : Bool) : ℝ := if r then 1/4 else -1/4

/-- Horizontal position of the center of a translated interval. -/
def abscissa (r : Bool) (i : Fin 3) (z : ℝ) := (i.val : ℝ) + 1 + horizontal (bias r) i z

/-- Height of the intersection of two distinct cores. -/
def level (r : Bool) (i j : Fin 3) : ℝ := 1/2 + bias r / 4 * (2 - i.val - j.val)

theorem level_comm (r : Bool) (i j : Fin 3) : level r i j = level r j i := by unfold level; ring

theorem level_mem (r : Bool) (i j : Fin 3) (hne : i ≠ j) :
    level r i j ∈ Ioo (3/8 : ℝ) (5/8) := by
  cases r <;> fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | norm_num [level,bias]

private theorem middle_offset_mem (r : Bool) (z : ℝ) :
    bias r * width z ^ 3 ∈ Icc (-(1/4) : ℝ) (1/4) := by
  obtain ⟨h₀,h₁⟩ := width_mem z
  have h : width z ^ 3 ≤ 1 := pow_le_one₀ h₀ h₁
  have h' := pow_nonneg h₀ 3
  cases r <;> norm_num [bias] <;> constructor <;> linarith

/-- The coincidence locus of each pair, including the product collars. -/
theorem abscissa_eq_iff (r : Bool) (i j : Fin 3) (hne : i ≠ j) (z : ℝ) :
    abscissa r i z = abscissa r j z ↔ z = level r i j := by
  have inner (hz : z ∈ Icc (3/8 : ℝ) (5/8)) :
      abscissa r i z = abscissa r j z ↔ z = level r i j := by
    obtain ⟨hw,ha⟩ := middle hz
    fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
      (simp only [abscissa,horizontal,hw,ha,level]; push_cast; constructor <;> intro h <;> linarith)
  constructor
  · intro he
    apply (inner ?_).mp he
    by_contra hout
    have h : axis z ≤ -1/2 ∨ 1/2 ≤ axis z := by
      by_cases hl : z < 3/8
      · exact Or.inl (axis_le_of_low hl.le)
      · exact Or.inr (le_axis_of_high (le_of_not_ge (fun hz ↦ hout ⟨le_of_not_gt hl,hz⟩)))
    obtain ⟨hl,hu⟩ := middle_offset_mem r z
    fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
      (norm_num [abscissa,horizontal] at he; rcases h with h | h <;> linarith)
  · rintro rfl
    exact (inner (Ioo_subset_Icc_self (level_mem r i j hne))).mpr rfl

theorem abscissa_deriv {r : Bool} {z : ℝ} (hz : z ∈ Ioo (3/8 : ℝ) (5/8)) (i : Fin 3) :
    deriv (abscissa r i) z = 4 * (1 - (i.val : ℝ)) := by
  let slope := 4 * (1 - (i.val : ℝ))
  let intercept : ℝ := if i = 1 then 2 + bias r else 2 * i.val
  have he : abscissa r i =ᶠ[𝓝 z] (fun t ↦ slope * t + intercept) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
    obtain ⟨hw,ha⟩ := middle (Ioo_subset_Icc_self ht)
    fin_cases i <;> norm_num [abscissa,horizontal,hw,ha,slope,intercept] <;> ring
  rw [he.deriv_eq]
  simpa only [id_eq, slope, mul_one] using (((hasDerivAt_id z).const_mul slope).add_const intercept).deriv

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (r : Bool) (a b c : SignedColor C)

/-- The actual parameter on the core of a band at a specified height. -/
def point (i : Fin 3) (z : ℝ) (hz : z ∈ Icc 0 1) : (tangle (bias r) a b c).val.surface.CorePoint := ⟨.inl i,z,hz⟩

theorem projectedCore_eq (i : Fin 3) (z : ℝ) :
    (tangle (bias r) a b c).val.surface.projectedCore (.inl i) z = (abscissa r i z,z) := by
  change picture (shiftedParam i _ _ (1/2,z)) = _
  rw [shiftedParam_apply]
  refine Prod.ext ?_ rfl
  dsimp [abscissa,picture,strips]
  ring

theorem location_point (i : Fin 3) (z hz) :
    (tangle (bias r) a b c).val.surface.location (point r a b c i z hz) = (abscissa r i z,z) :=
  projectedCore_eq r a b c i z

theorem depth_point (i : Fin 3) (z hz) :
    (tangle (bias r) a b c).val.surface.depthCoord (point r a b c i z hz) = depth i z := by
  change (shiftedParam i _ _ (1/2,z)).2.1 = _
  rw [shiftedParam_apply]
  rfl

theorem tangent_point (i : Fin 3) (z hz) :
    (tangle (bias r) a b c).val.surface.tangent (point r a b c i z hz) = (deriv (abscissa r i) z,1) := by
  change deriv ((tangle (bias r) a b c).val.surface.projectedCore (.inl i)) z = _
  rw [funext (projectedCore_eq r a b c i)]
  have hd := (contDiff_horizontal (bias r) i).differentiable (by decide) z
  have hx : DifferentiableAt ℝ (abscissa r i) z := hd.const_add _
  exact (hx.hasDerivAt.prodMk (hasDerivAt_id z)).deriv

theorem exists_point (p : (tangle (bias r) a b c).val.surface.CorePoint) :
    ∃ (i : Fin 3) (z : ℝ) (hz : z ∈ Icc 0 1), p = point r a b c i z hz := by
  obtain ⟨i | u,z⟩ := p
  · exact ⟨i,z.val,z.property,rfl⟩
  · exact u.elim0

theorem overcrossing_point_iff (i j : Fin 3) (z w hz hw) :
    (tangle (bias r) a b c).val.surface.Overcrossing (point r a b c i z hz) (point r a b c j w hw) ↔
      i < j ∧ z = level r i j ∧ w = z := by
  unfold RibbonSurface.Overcrossing
  simp only [location_point, depth_point, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨he,rfl⟩,hd⟩
    have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hd
    obtain rfl := (abscissa_eq_iff r i j hn z).mp he
    rw [depth,depth,(middle (Ioo_subset_Icc_self (level_mem r i j hn))).1,mul_one,mul_one] at hd
    exact ⟨by exact_mod_cast (show (i.val : ℝ) < j.val by linarith),rfl,rfl⟩
  · rintro ⟨h,rfl,rfl⟩
    refine ⟨⟨(abscissa_eq_iff r i j h.ne _).mpr rfl,rfl⟩,?_⟩
    rw [depth,depth,(middle (Ioo_subset_Icc_self (level_mem r i j h.ne))).1,mul_one,mul_one]
    exact sub_lt_sub_right (Nat.cast_lt.mpr h) _

end

end Turaev94.RibbonGraphs.TriplePoint
