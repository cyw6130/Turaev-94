/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Signed change of variables near the crossings of two curves

On an angular parameter square the projected displacement of the curves is a
plane map. Near a regular value, integration of its signed Jacobian reduces
to a sum over the inverse branches. The compact domain may select only the
overpassing sheets, provided that all its zeros lie in its interior.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open Set Function Filter MeasureTheory Topology
open scoped ContDiff

private abbrev Plane := Fin 2 → ℝ

private theorem exists_regular_sheet (f : Plane → Plane) (hf : ContDiff ℝ ∞ f)
    (a : Plane) (ha : (fderiv ℝ f a).det ≠ 0) :
    ∃ U : Set Plane, IsOpen U ∧ a ∈ U ∧ InjOn f U ∧
      ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) := by
  let e := (LinearMap.equivOfIsUnitDet (f := (fderiv ℝ f a).toLinearMap)
    (isUnit_iff_ne_zero.mpr ha)).toContinuousLinearEquiv
  have he : (e : Plane →L[ℝ] Plane) = fderiv ℝ f a := by
    ext v j
    exact congrArg (· j) (LinearMap.equivOfIsUnitDet_apply (f := (fderiv ℝ f a).toLinearMap) _ v)
  have d := hf.contDiffAt (x := a) |>.hasStrictFDerivAt_fderiv (by simp)
  rw [← he] at d
  let h := d.toOpenPartialHomeomorph f
  exact ⟨h.source,h.open_source,d.mem_toOpenPartialHomeomorph_source,h.injOn,
    fun W sub op ↦ h.isOpen_image_of_subset_source op sub⟩

/-- Integration over a compact collection of regular sheets counts the sheets
with their local orientation signs. One target neighborhood works for every
continuous weight supported there, including at a regular value with empty fiber. -/
theorem exists_nhds_signed_crossing_integral (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hf : ContDiff ℝ ∞ f) {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    (S : Finset (Fin 2 → ℝ)) (roots : ∀ x, x ∈ S ↔ x ∈ K ∧ f x = 0)
    (regular : ∀ x ∈ S, x ∈ interior K ∧ (fderiv ℝ f x).det ≠ 0) :
    ∃ V ∈ 𝓝 (0 : Fin 2 → ℝ), ∀ b : (Fin 2 → ℝ) → ℝ, Continuous b → support b ⊆ V →
      (∫ x in K, (fderiv ℝ f x).det * b (f x)) =
        (∑ x ∈ S, if 0 < (fderiv ℝ f x).det then (1 : ℝ) else -1) * ∫ y, b y := by
  classical
  let det (x : Plane) := (fderiv ℝ f x).det
  have cont : Continuous det := ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))
  obtain ⟨N,hN,sep⟩ := S.finite_toSet.t2_separation
  choose U op mem inj image using fun a : S ↦ exists_regular_sheet f hf a (regular a a.property).2
  let W (a : S) := ((U a ∩ N a) ∩ interior K) ∩ {x | 0 < det a * det x}
  have openW (a) : IsOpen (W a) := ((op a |>.inter (hN a).2).inter isOpen_interior).inter
    (isOpen_lt continuous_const (continuous_const.mul cont))
  have memW (a : S) : a.val ∈ W a :=
    ⟨⟨⟨mem a,(hN a).1⟩,(regular _ a.property).1⟩,mul_self_pos.mpr (regular _ a.property).2⟩
  have inU (a : S) : W a ⊆ U a := fun _ hx ↦ hx.1.1.1
  have inK (a : S) : W a ⊆ K := fun _ hx ↦ interior_subset hx.1.2
  have disj : Pairwise (Disjoint on W) := fun a b hab ↦
    (sep a.property b.property (fun h ↦ hab (Subtype.ext h))).mono
      (fun _ hx ↦ hx.1.1.2) (fun _ hx ↦ hx.1.1.2)
  let bad := f '' (K \ ⋃ a, W a)
  have closed : IsClosed bad := ((hK.diff (isOpen_iUnion openW)).image hf.continuous).isClosed
  have good : (0 : Plane) ∉ bad := by
    rintro ⟨x,⟨hx,hn⟩,he⟩
    exact hn (mem_iUnion.mpr ⟨⟨x,(roots x).mpr ⟨hx,he⟩⟩,memW _⟩)
  let V := badᶜ ∩ ⋂ a, f '' W a
  have openV : IsOpen V := closed.isOpen_compl.inter
    (isOpen_iInter_of_finite fun a ↦ image a (W a) (inU a) (openW a))
  have zeroV : (0 : Plane) ∈ V := ⟨good,mem_iInter.mpr fun a ↦
    ⟨a,memW a,((roots a).mp a.property).2⟩⟩
  refine ⟨V,openV.mem_nhds zeroV,fun b hb hV ↦ ?_⟩
  let integrand (x : Plane) := det x * b (f x)
  have intK : IntegrableOn integrand K := (cont.mul (hb.comp hf.continuous)).continuousOn.integrableOn_compact hK
  have eq (a : S) : (∫ x in W a, integrand x) =
      (if 0 < det a then (1 : ℝ) else -1) * ∫ y, b y := by
    have full : (∫ y in f '' W a, b y) = ∫ y, b y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        by_contra hn
        exact hy (mem_iInter.mp (hV hn).2 a)
    have var := integral_image_eq_integral_abs_det_fderiv_smul volume (openW a).measurableSet
      (fun x _ ↦ (hf.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      ((inj a).mono (inU a)) b
    rw [full] at var
    rw [var,← integral_const_mul]
    apply setIntegral_congr_fun (openW a).measurableSet
    intro x hx
    have hp : 0 < det a * det x := hx.2
    change det x * _ = (if 0 < det a then (1 : ℝ) else -1) * (|det x| * _)
    rcases mul_pos_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · simp [h₁,abs_of_pos h₂]
    · simp [h₁.not_gt,abs_of_neg h₂]
  calc
    _ = ∫ x in ⋃ a, W a, integrand x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK.isClosed.measurableSet (iUnion_subset inK)
        fun x hx ↦ by
          have nz : b (f x) = 0 := by
            by_contra h
            exact (hV h).1 ⟨x,hx,rfl⟩
          simp [integrand,nz]
    _ = ∑ a : S, ∫ x in W a, integrand x :=
      integral_iUnion_fintype (fun a ↦ (openW a).measurableSet) disj (fun a ↦ intK.mono_set (inK a))
    _ = _ := by
      simp only [eq,← Finset.sum_mul,← Finset.attach_eq_univ]
      exact congrArg (· * ∫ y, b y) (Finset.sum_attach S (fun x ↦ if 0 < det x then (1 : ℝ) else -1))

end Turaev94.KirbyCalculus
