/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.PeriodicPolygonalCore
public import Turaev94.RibbonGraphs.RealizationProofs.Bend

/-!
# Horizontal chords at the minimum of the quadratic cup

On a uniform mesh with an odd number of chords, reflection about the minimum
exchanges the ends of the middle chord. Its constant height survives on the
open interval between the two rounding windows.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Filter Set StandardProjection RoundedMesh
open scoped Topology ContDiff

namespace RoundedMesh

/-- An odd number of chords leaves a horizontal segment at the midpoint of
any curve whose height is invariant under parameter reflection. -/
theorem inscribed_locally_constant_height_of_reflection (f : ℝ → Space) (m : ℕ)
    (symmetry : ∀ u, (f (1-u)).2.2 = (f u).2.2) :
    let M := unitMesh (2*m)
    (fun u ↦ (M.inscribed f (2*m) u).2.2) =ᶠ[𝓝 (1/2 : ℝ)] fun _ ↦ (f (M.knot m)).2.2 := by
  let M := unitMesh (2*m)
  have reflect : M.knot m + M.knot (m+1) = 1 := by
    simp only [M, RoundedMesh.knot, unitMesh, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    field_simp
    ring
  have equal : (f (M.knot (m+1))).2.2 = (f (M.knot m)).2.2 := by
    rw [show M.knot (m+1) = 1-M.knot m by linarith only [reflect], symmetry]
  have gap := M.separated
  have step := M.knot_succ m
  have lo : M.knot m + M.radius < 1/2 := by linarith only [gap,step,reflect]
  have hi : 1/2 < M.knot (m+1) - M.radius := by linarith only [gap,step,reflect]
  filter_upwards [Ioo_mem_nhds lo hi] with u hu
  change (M.arc (f ∘ M.knot) (2*m) u).2.2 = _
  rw [M.arc_on_chord _ (show m ≤ 2*m by omega) (Ioo_subset_Icc_self hu)]
  change (f (M.knot m)).2.2 + (u - M.knot m) *
    (M.step⁻¹ * ((f (M.knot (m+1))).2.2 - (f (M.knot m)).2.2)) = (f (M.knot m)).2.2
  rw [equal, sub_self, mul_zero, mul_zero, add_zero]

/-- The same horizontal segment occurs in the middle copy of the tripled mesh
used to round a closed core. -/
theorem periodicInscribed_locally_constant_height_of_reflection (f : ℝ → Space) (m : ℕ)
    (symmetry : ∀ u, (f (1-u)).2.2 = (f u).2.2) :
    ∃ c : ℝ, (fun u ↦ (periodicInscribed (2*m) f u).2.2) =ᶠ[𝓝 (1/2:ℝ)] fun _ ↦ c := by
  let g (u : ℝ) := f (3*u-1)
  have flat := inscribed_locally_constant_height_of_reflection g (3*m+1) (fun u ↦ by
    dsimp only [g]
    rw [show 3*(1-u)-1 = 1-(3*u-1) by ring, symmetry])
  let j (u : ℝ) := (u+1)/3
  have atMid : Tendsto j (𝓝 (1/2:ℝ)) (𝓝 (1/2:ℝ)) := by
    have cont : Continuous j := (continuous_id.add continuous_const).div_const 3
    simpa only [show j (1/2) = 1/2 by dsimp [j]; norm_num] using cont.tendsto (1/2)
  refine ⟨(g ((unitMesh (2*(3*m+1))).knot (3*m+1))).2.2, ?_⟩
  filter_upwards [flat.comp_tendsto atMid,
    Ioo_mem_nhds (show (0:ℝ) < 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)] with u hu inter
  unfold periodicInscribed middlePeriod
  rw [(toIcoMod_eq_self _).mpr (by simpa only [zero_add] using (show u ∈ Ico (0:ℝ) 1 from ⟨inter.1.le,inter.2⟩))]
  rw [show 3*(2*m)+2 = 2*(3*m+1) by omega]
  exact hu

end RoundedMesh

namespace QuadraticBend

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private theorem middle_chord_height (V : C) (m : ℕ) :
    let M := unitMesh (2*m)
    let f := (coloredCup V).val.surface.coreCurve (.inl (0 : Fin 1))
    (fun u ↦ (M.inscribed f (2*m) u).2.2) =ᶠ[𝓝 (1/2 : ℝ)] fun _ ↦ (f (M.knot m)).2.2 := by
  apply inscribed_locally_constant_height_of_reflection
  intro u
  have height := heightFunction_eq (cup_chart V) (0 : Fin 1)
  change (coloredCup V).val.surface.heightFunction (.inl (0 : Fin 1)) (1-u) =
    (coloredCup V).val.surface.heightFunction (.inl (0 : Fin 1)) u
  rw [height]
  simp only [coreHeight, depth, sub_sub_cancel]
  ring

/-- Even at arbitrarily small position and velocity error, the rounded core of
the sliced quadratic cup can have constant height on a neighborhood of its minimum. -/
theorem exists_inscribed_cup_locally_constant_height (V : C) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let f := (coloredCup V).val.surface.coreCurve (.inl (0 : Fin 1))
    ∃ n ≥ N, let p := (unitMesh n).inscribed f n
             (p 0 = f 0 ∧ p 1 = f 1) ∧
             (∀ u ∈ Icc (0:ℝ) 1, ‖p u - f u‖ < ε ∧ ‖deriv p u - deriv f u‖ < ε) ∧
             ∃ c : ℝ, (fun u ↦ (p u).2.2) =ᶠ[𝓝 (1/2 : ℝ)] fun _ ↦ c := by
  let f := (coloredCup V).val.surface.coreCurve (.inl (0 : Fin 1))
  have sm : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ f x.2) :=
    ((coloredCup V).val.surface.contDiff_coreCurve _).comp contDiff_snd
  obtain ⟨K, fine⟩ := eventually_atTop.mp (eventually_inscribed_close sm hε)
  let m := max K N
  refine ⟨2*m, by dsimp [m]; omega, inscribed_endpoints f _, fine _ (by dsimp [m]; omega) 0 (by simp), ?_⟩
  exact ⟨_, middle_chord_height V m⟩

/-- A band carrying this inscribed core on the unit interval cannot have a complete
generic slicing. At the midpoint both a minimum and a maximum occur at the same height. -/
theorem not_nonempty_slicedProjection_of_inscribed_cup
    {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
    (D : StandardProjection G) (i : Fin G.surface.bands) (V : C) (m : ℕ)
    (core : EqOn (G.surface.coreCurve (.inl i)) ((unitMesh (2*m)).inscribed
      ((coloredCup V).val.surface.coreCurve (.inl (0 : Fin 1))) (2*m)) (Icc 0 1)) :
    ¬ Nonempty D.SlicedProjection := by
  rintro ⟨d⟩
  let p : G.surface.CorePoint := ⟨.inl i, 1/2, by change (1/2:ℝ) ∈ Icc 0 1; constructor <;> norm_num⟩
  have interior' : G.surface.InteriorParameter p := by
    change (1/2:ℝ) ∈ Ioo 0 1
    constructor <;> norm_num
  have near := (middle_chord_height V m)
  let f := (coloredCup V).val.surface.coreCurve (.inl (0 : Fin 1))
  have same : G.surface.heightFunction (.inl i) =ᶠ[𝓝 (1/2:ℝ)]
      fun u ↦ ((unitMesh (2*m)).inscribed f (2*m) u).2.2 := by
    filter_upwards [Icc_mem_nhds (show (0:ℝ) < 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num)]
      with x hx
    exact congrArg (fun v : Space ↦ v.2.2) (core hx)
  have flat := same.trans near
  have minimum : (Event.minimum p).Occurs := ⟨interior', by
    filter_upwards [flat] with x hx
    exact le_of_eq (flat.eq_of_nhds.trans hx.symm)⟩
  have maximum : (Event.maximum p).Occurs := ⟨interior', by
    filter_upwards [flat] with x hx
    exact le_of_eq (hx.trans flat.eq_of_nhds.symm)⟩
  exact (d.generic.isolated _ _ minimum maximum (by intro h; cases h)).elim
    (lt_irrefl _) (lt_irrefl _)

end QuadraticBend

end Turaev94.RibbonGraphs
