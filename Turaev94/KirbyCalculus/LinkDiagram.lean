/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Regular projections of framed surgery links

An oriented component is parametrized by an angle modulo 2π. Its projection
lies in the oriented picture plane with coordinates (x,z). The depth increases
towards the viewer, so the spatial lift has coordinates (x,−depth,z).
The framing number specifies the longitude relative to the Seifert longitude.
The diagonal of the surgery matrix uses this absolute framing. The mixed
entries use half the signed count of crossings between the two components
(Turaev 1994, I.2.1, II.2.2 and the lecture note §§2.1, 6).
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open Set
open scoped ContDiff

/-- One parameter on one oriented component, with a unique representative of its angle. -/
abbrev LinkParameter (m : ℕ) := Fin m × Ico (0 : ℝ) (2 * Real.pi)

/-- Smooth immersed planar curves with height lifts to the ambient three-space. -/
structure LinkProjection (m : ℕ) where
  plane : Fin m → ℝ → ℂ
  depth : Fin m → ℝ → ℝ
  smooth_plane : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (plane i)
  smooth_depth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (depth i)
  periodic_plane : ∀ i, Function.Periodic (plane i) (2 * Real.pi)
  periodic_depth : ∀ i, Function.Periodic (depth i) (2 * Real.pi)
  regular : ∀ i t, deriv (plane i) t ≠ 0

namespace LinkProjection

variable {m : ℕ} (P : LinkProjection m)

/-- Location of a point in the diagram. -/
def projected (a : LinkParameter m) : ℂ := P.plane a.1 a.2

/-- Location of the same point in right-handed (x,y,z) coordinates. -/
def lifted (a : LinkParameter m) : ℝ × ℝ × ℝ :=
  ((P.projected a).re, -P.depth a.1 a.2, (P.projected a).im)

/-- Every crossing is counted once, with its overpass first. -/
def crossings : Set (LinkParameter m × LinkParameter m) :=
  {p | P.projected p.1 = P.projected p.2 ∧ P.depth p.2.1 p.2.2 < P.depth p.1.1 p.1.2}

/-- The oriented area of the two projected tangents. -/
noncomputable def tangentDet (a b : LinkParameter m) : ℝ :=
  let u := deriv (P.plane a.1) a.2
  let v := deriv (P.plane b.1) b.2
  u.re * v.im - u.im * v.re

end LinkProjection

/-- A generic planar diagram of a labeled framed surgery link. The lift embeds the
disjoint component circles, and all projected multiple points are ordinary double points. -/
structure FramedLinkDiagram (m : ℕ) extends LinkProjection m where
  embedded : Function.Injective toLinkProjection.lifted
  double_points : ∀ a b c, a ≠ b → toLinkProjection.projected a = toLinkProjection.projected b →
    toLinkProjection.projected a = toLinkProjection.projected c → c = a ∨ c = b
  transverse : ∀ p ∈ toLinkProjection.crossings, toLinkProjection.tangentDet p.1 p.2 ≠ 0
  finite_crossings : toLinkProjection.crossings.Finite
  framing : Fin m → ℤ

namespace FramedLinkDiagram

variable {m : ℕ} (D : FramedLinkDiagram m)

/-- Sum of the signs of the crossings with component i over component j. -/
noncomputable def overcrossingSum (i j : Fin m) : ℤ :=
  ∑ p ∈ D.finite_crossings.toFinset, if p.1.1 = i ∧ p.2.1 = j then
    (if 0 < D.tangentDet p.1 p.2 then 1 else -1) else 0

/-- The self-writhe is the blackboard framing of the displayed component. -/
noncomputable def writhe (i : Fin m) : ℤ := D.overcrossingSum i i

/-- Turaev's integral surgery matrix, computed from the lifted diagram. -/
noncomputable def linkingMatrix : Matrix (Fin m) (Fin m) ℤ :=
  fun i j ↦ if i = j then D.framing i else
    (D.overcrossingSum i j + D.overcrossingSum j i) / 2

@[simp]
theorem linkingMatrix_diag (i : Fin m) : D.linkingMatrix i i = D.framing i := ite_eq_left rfl

theorem linkingMatrix_symm (i j : Fin m) : D.linkingMatrix i j = D.linkingMatrix j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [linkingMatrix, ite_eq_right h, ite_eq_right (Ne.symm h), add_comm]

theorem linkingMatrix_isHermitian : (D.linkingMatrix.map ((↑) : ℤ → ℝ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial, D.linkingMatrix_symm j i]

/-- Signature of the real surgery form, with zero eigenvalues omitted (II.2.2). -/
noncomputable def signature : ℤ :=
  ∑ i : Fin m, let eigenvalue := D.linkingMatrix_isHermitian.eigenvalues i
    if 0 < eigenvalue then 1 else if eigenvalue < 0 then -1 else 0

end FramedLinkDiagram

end Turaev94.KirbyCalculus
