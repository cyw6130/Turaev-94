/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding
public import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Real parameters near an annular seam

Closed fundamental intervals give a compact parameter space for all the cores. A chart
at an annular point can use any real lift of its angle. Translating the lift preserves
the space curve, the projected velocity, and the underlying core point.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set
open scoped ContDiff

variable {k l : ℕ} (G : RibbonSurface k l)

noncomputable section

/-- Band parameters lie in the closed interval. Every real angle parametrizes an annulus. -/
def AdmissibleParameter : G.Strand → ℝ → Prop
  | .inl _, u => u ∈ Icc 0 1
  | .inr _, _ => True

/-- The core point given by a real lift, reducing annular angles to the fundamental interval. -/
def corePointAt (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) : G.CorePoint :=
  ⟨r, match r with
    | .inl _ => ⟨u, hu⟩
    | .inr _ => ⟨toIcoMod zero_lt_one 0 u, toIcoMod_mem_Ico' zero_lt_one u⟩⟩

theorem admissibleParameter_of_mem_Icc (r : G.Strand) {u : ℝ} (hu : u ∈ Icc 0 1) :
    G.AdmissibleParameter r u := by
  cases r
  · exact hu
  · trivial

theorem coreParam_mem_Icc (p : G.CorePoint) : p.2.val ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨r | r, u⟩ := p
  · exact u.property
  · exact Ico_subset_Icc_self u.property

theorem corePointAt_self (p : G.CorePoint) :
    G.corePointAt p.1 p.2.val (G.admissibleParameter_of_mem_Icc _ (G.coreParam_mem_Icc p)) = p := by
  obtain ⟨b | a, u⟩ := p
  · rfl
  · apply congrArg (fun t ↦ (⟨.inr a, t⟩ : G.CorePoint))
    apply Subtype.ext
    exact (toIcoMod_eq_self _).mpr (by rw [zero_add]; exact u.property)

private theorem periodic_core (a : Fin G.annuli) : Function.Periodic (G.coreCurve (.inr a)) 1 :=
  (G.annulus a).periodic (1/2) (by norm_num)

private theorem periodic_velocity (a : Fin G.annuli) :
    Function.Periodic (deriv (G.projectedCore (.inr a))) 1 := by
  have h : Function.Periodic (G.projectedCore (.inr a)) 1 :=
    fun u ↦ congrArg picture (G.periodic_core a u)
  exact fun u ↦ (deriv_comp_add_const _ 1 u).symm.trans (congrArg (fun f ↦ deriv f u) (funext h))

/-- The central curve is unchanged by reducing an angle to the fundamental interval. -/
theorem coreCurve_corePointAt (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) :
    G.coreCurve r (G.corePointAt r u hu).2.val = G.coreCurve r u := by
  cases r with
  | inl => rfl
  | inr a => exact (G.periodic_core a).sub_zsmul_eq _

theorem location_corePointAt (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) :
    G.location (G.corePointAt r u hu) = G.projectedCore r u :=
  congrArg picture (G.coreCurve_corePointAt r u hu)

theorem tangent_corePointAt (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) :
    G.tangent (G.corePointAt r u hu) = deriv (G.projectedCore r) u := by
  cases r with
  | inl => rfl
  | inr a => exact (G.periodic_velocity a).sub_zsmul_eq _

/-- An integer shift takes a neighborhood of any real lift to a neighborhood of the
canonical parameter. This also applies to the upper endpoint of the closed angular interval. -/
theorem exists_coreParam_shift (r : G.Strand) (u : ℝ) (hu : G.AdmissibleParameter r u) :
    ∃ shift : ℝ, u + shift = (G.corePointAt r u hu).2.val ∧
      (∀ v, G.coreCurve r (v + shift) = G.coreCurve r v) ∧
      ∀ v (hv : G.AdmissibleParameter r v), ∃ hw : G.AdmissibleParameter r (v + shift),
        G.corePointAt r (v + shift) hw = G.corePointAt r v hv := by
  cases r with
  | inl b =>
    exact ⟨0, add_zero _, fun v ↦ congrArg _ (add_zero v), fun v hv ↦ by
      have hw : G.AdmissibleParameter (.inl b) (v + 0) := (add_zero v).symm ▸ hv
      exact ⟨hw, congrArg (fun t ↦ (⟨.inl b, t⟩ : G.CorePoint)) (Subtype.ext (add_zero v))⟩⟩
  | inr a =>
    let n := toIcoDiv (zero_lt_one' ℝ) 0 u
    refine ⟨-(n • (1 : ℝ)), (sub_eq_add_neg ..).symm, fun v ↦ ?_, fun v _ ↦ ⟨trivial, ?_⟩⟩
    · simpa only [sub_eq_add_neg] using (G.periodic_core a).sub_zsmul_eq (x := v) n
    · apply congrArg (fun t ↦ (⟨.inr a, t⟩ : G.CorePoint))
      apply Subtype.ext
      simpa only [sub_eq_add_neg] using toIcoMod_sub_zsmul zero_lt_one 0 v n

end

end Turaev94.RibbonGraphs.RibbonSurface
