/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.HeightContinuation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Ring

/-!
# Generic height degeneracies in a time-parameter chart

Adding a quadratic polynomial in the strand parameter to the height perturbs
its first derivative by an affine function. A degenerate critical point gives
the two polynomial coefficients as functions of time and strand parameter.
The equal-dimensional Sard theorem applied to that map gives both unfolding
conditions and finiteness on compact parts of the chart.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

private def degeneracyCoefficients (V : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2 * strandDeriv V x - V x, -strandDeriv V x)

private theorem degeneracyCoefficients_eq_iff (V : ℝ × ℝ → ℝ) (x a : ℝ × ℝ) :
    degeneracyCoefficients V x = a ↔ V x + a.1 + a.2 * x.2 = 0 ∧ strandDeriv V x + a.2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨by dsimp [degeneracyCoefficients]; ring, add_neg_cancel _⟩
  · rintro ⟨h, h'⟩
    apply Prod.ext
    · change x.2 * strandDeriv V x - V x = a.1
      linear_combination x.2 * h' - h
    · change -strandDeriv V x = a.2
      linarith only [h']

/-- Almost every value of a differentiable map of the time-parameter plane is regular. -/
theorem ae_regular_fiber {F : ℝ × ℝ → ℝ × ℝ} (hF : Differentiable ℝ F) :
    ∀ᵐ a : ℝ × ℝ, ∀ x, F x = a → Function.Injective (fderiv ℝ F x) := by
  let S := {x | ¬ Function.Injective (fderiv ℝ F x)}
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  have hn : volume (F '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (s := S) (f := F) (f' := fun x ↦ fderiv ℝ F x)
      (fun x _ ↦ (hF x).hasFDerivAt.hasFDerivWithinAt)
    intro x hx
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun he ↦ hx (LinearMap.ker_eq_bot.mp he))
  filter_upwards [compl_mem_ae_iff.mpr hn] with a ha x he
  by_contra hx
  exact ha ⟨x, hx, he⟩

/-- A regular fiber in the time-parameter plane is finite on compact subsets. -/
theorem finite_regular_fiber {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    {a : ℝ × ℝ} (hr : ∀ x, F x = a → Function.Injective (fderiv ℝ F x))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) : {x ∈ K | F x = a}.Finite := by
  have hc := hK.inter_right (isClosed_eq hF.continuous (continuous_const (y := a)))
  apply hc.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have ker := LinearMap.ker_eq_bot.mpr (hr x hx.2)
  have onto := LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (hr x hx.2))
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x) ker onto
  have df : HasStrictFDerivAt F (A : _ →L[ℝ] _) x := hF.contDiffAt.hasStrictFDerivAt_fderiv (by decide)
  let e := df.toOpenPartialHomeomorph F
  have hx' : x ∈ e.source := df.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source, e.open_source, Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hx', hx⟩)⟩
  rintro y ⟨hy, _, hfy⟩
  exact e.injOn hy hx' (hfy.trans hx.2.symm)

private theorem unfolding_of_injective {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (x : ℝ × ℝ) (hi : Function.Injective (fderiv ℝ (degeneracyCoefficients V) x)) :
    fderiv ℝ V x (1, 0) ≠ 0 ∧ strandDeriv (strandDeriv V) x ≠ 0 := by
  let A := strandDeriv V
  have hA := (contDiff_strandDeriv hV).differentiable (by decide)
  have hv := hV.differentiable (by decide)
  let P := fderiv ℝ (degeneracyCoefficients V) x
  have val (v : ℝ × ℝ) :
      P v = (v.2 * A x + x.2 * fderiv ℝ A x v - fderiv ℝ V x v, -fderiv ℝ A x v) := by
    have h := (((hasFDerivAt_snd.mul (hA x).hasFDerivAt).sub (hv x).hasFDerivAt).prodMk
      (hA x).hasFDerivAt.neg).fderiv
    change fderiv ℝ (fun z : ℝ × ℝ ↦ (z.2 * A z - V z, -A z)) x v = _
    erw [h]
    refine Prod.ext ?_ rfl
    change x.2 * fderiv ℝ A x v + A x * v.2 - fderiv ℝ V x v =
      v.2 * A x + x.2 * fderiv ℝ A x v - fderiv ℝ V x v
    ring
  have deriv_expansion (v : ℝ × ℝ) : fderiv ℝ V x v =
      v.1 * fderiv ℝ V x (1, 0) + v.2 * A x := by
    have he : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [he, map_add, map_smul, map_smul, ← strandDeriv_eq_fderiv (hv x)]
    rfl
  constructor
  · intro ht
    obtain ⟨v, h⟩ := (LinearMap.injective_iff_surjective (f := P.toLinearMap)).mp hi (1, 0)
    change P v = (1, 0) at h
    rw [val, deriv_expansion, ht] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp only at h₁ h₂
    rw [neg_eq_zero.mp h₂] at h₁
    linarith only [h₁]
  · intro hu
    have hp : P (0, 1) = 0 := by
      rw [val, ← strandDeriv_eq_fderiv (hA x), hu, ← strandDeriv_eq_fderiv (hv x)]
      simp [A]
    exact one_ne_zero (congrArg Prod.snd (hi (hp.trans P.map_zero.symm)))

/-- For almost every affine perturbation of a scalar equation, its multiple roots are
simple folds, finite on compact time-parameter regions. -/
theorem ae_affine_simple_folds {V : ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V) :
    ∀ᵐ a : ℝ × ℝ,
      let S := {x : ℝ × ℝ | V x + a.1 + a.2 * x.2 = 0 ∧ strandDeriv V x + a.2 = 0}
      (∀ x ∈ S, fderiv ℝ V x (1, 0) ≠ 0 ∧ strandDeriv (strandDeriv V) x ≠ 0) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K → (K ∩ S).Finite := by
  let F := degeneracyCoefficients V
  have hA := contDiff_strandDeriv hV
  have hF : ContDiff ℝ ∞ F := ((contDiff_snd.mul hA).sub hV).prodMk hA.neg
  filter_upwards [ae_regular_fiber (hF.differentiable (by decide))] with a hr
  constructor
  · intro x hx
    exact unfolding_of_injective hV x (hr x ((degeneracyCoefficients_eq_iff V x a).mpr hx))
  · intro K hK
    exact (finite_regular_fiber hF hr hK).subset fun x hx ↦
      ⟨hx.1, (degeneracyCoefficients_eq_iff V x a).mpr hx.2⟩

/-- A quadratic height perturbation on one parameter chart. -/
def perturbedHeight (H : ℝ × ℝ → ℝ) (a x : ℝ × ℝ) : ℝ :=
  H x + a.1 * x.2 + a.2 * x.2 ^ 2 / 2

private theorem perturbed_velocity {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (a : ℝ × ℝ) :
    strandDeriv (perturbedHeight H a) = fun x ↦ strandDeriv H x + a.1 + a.2 * x.2 := by
  funext x
  have height := ((hH.comp (contDiff_prodMk_right x.1)).differentiable (by decide) x.2).hasDerivAt
  have dv := (height.add ((hasDerivAt_id x.2).const_mul a.1)).add
    ((((hasDerivAt_id x.2).pow 2).const_mul a.2).div_const 2)
  change deriv (fun u ↦ H (x.1, u) + a.1 * u + a.2 * u ^ 2 / 2) x.2 = _
  erw [dv.deriv]
  change strandDeriv H x + a.1 * 1 + a.2 * (2 * x.2 ^ (2-1) * 1) / 2 = _
  ring

private theorem perturbed_acceleration {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (a : ℝ × ℝ) :
    strandDeriv (strandDeriv (perturbedHeight H a)) =
      fun x ↦ strandDeriv (strandDeriv H) x + a.2 := by
  rw [perturbed_velocity hH]
  funext x
  have hv := (((contDiff_strandDeriv hH).comp
    (contDiff_prodMk_right x.1)).differentiable (by decide) x.2).hasDerivAt
  have hd := (hv.add_const a.1).add ((hasDerivAt_id x.2).const_mul a.2)
  exact hd.deriv.trans (by simp only [mul_one]; rfl)

/-- Almost every coefficient pair gives only simple degeneracies, finitely many on compact sets. -/
theorem ae_perturbedHeight_simple_degeneracies {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    ∀ᵐ a : ℝ × ℝ,
      let V := strandDeriv (perturbedHeight H a)
      let S := {x | V x = 0 ∧ strandDeriv V x = 0}
      (∀ x ∈ S, deriv (fun t ↦ V (t, x.2)) x.1 ≠ 0 ∧ strandDeriv (strandDeriv V) x ≠ 0) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K → (K ∩ S).Finite := by
  filter_upwards [ae_affine_simple_folds (contDiff_strandDeriv hH)] with a h
  obtain ⟨hfold, hfin⟩ := h
  constructor
  · intro x hx
    have ⟨hv, hA⟩ := hx
    rw [perturbed_velocity hH] at hv
    rw [perturbed_acceleration hH] at hA
    obtain ⟨ht, hu⟩ := hfold x ⟨hv, hA⟩
    constructor
    · rw [perturbed_velocity hH]
      simp only [deriv_add_const]
      have h := ((contDiff_strandDeriv hH).differentiable (by decide) x).hasFDerivAt.comp_hasDerivAt
        x.1 ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
      exact h.deriv.symm ▸ ht
    · rw [perturbed_acceleration hH]
      simpa only [strandDeriv, deriv_add_const] using hu
  · intro K hK
    exact (hfin K hK).subset fun x hx ↦ ⟨hx.1,
      congrFun (perturbed_velocity hH a) x ▸ hx.2.1,
      congrFun (perturbed_acceleration hH a) x ▸ hx.2.2⟩

/-- For arbitrarily small chart perturbations, degeneracies of the perturbed
height have both nonzero mixed time-parameter derivative and nonzero third
strand derivative. The same coefficients work on every compact subregion. -/
theorem exists_perturbedHeight_simple_degeneracies {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ × ℝ, ‖a‖ < ε ∧
      let V := strandDeriv (perturbedHeight H a)
      let S := {x | V x = 0 ∧ strandDeriv V x = 0}
      (∀ x ∈ S, deriv (fun t ↦ V (t, x.2)) x.1 ≠ 0 ∧ strandDeriv (strandDeriv V) x ≠ 0) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K → (K ∩ S).Finite := by
  obtain ⟨a, ha, hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure (ℝ × ℝ)) 0 hε).ne'
    (ae_restrict_of_ae (ae_perturbedHeight_simple_degeneracies hH))
  exact ⟨a, by simpa only [Metric.mem_ball, dist_zero_right] using ha, hh⟩

end

end Turaev94.RibbonGraphs.AmbientIsotopy
