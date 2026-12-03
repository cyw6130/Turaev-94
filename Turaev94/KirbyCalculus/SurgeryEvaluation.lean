/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.SlicedDiagram
public import Turaev94.KirbyCalculus.LinkDiagram

/-!
# The surgery form and color sum of a sliced diagram

A crossing contributes its oriented sign to the writhe or to the signed mixed
crossing count. A single band twist contributes its handedness to the framing
regardless of the direction of the core. Empty diagrams implement the empty
surgery presentation of II.2.2.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m : ℕ}

namespace MarkedEvent

/-- Signed count between ordered component labels at this event. -/
def crossingCount (i j : Fin m) : MarkedEvent C m → ℤ
  | .cross sign a b =>
    match strandLabel a, strandLabel b with
    | .inl k, .inl l =>
      if k = i ∧ l = j then signValue sign * strandDirection a * strandDirection b else 0
    | _, _ => 0
  | _ => 0

/-- A band twist has the same framing sign in either core direction. -/
def twistCount (i : Fin m) : MarkedEvent C m → ℤ
  | .twist sign a =>
    match strandLabel a with
    | .inl k => if k = i then signValue sign else 0
    | .inr _ => 0
  | _ => 0

end MarkedEvent

namespace SlicedSurgeryDiagram

/-- The integral matrix of the surgery components, read from the displayed strips. -/
def linkingMatrix (d : SlicedSurgeryDiagram C m) : Matrix (Fin m) (Fin m) ℤ := fun i j ↦
  if i = j then
    (d.movie.slices.map fun s ↦ s.event.crossingCount i i + s.event.twistCount i).sum
  else
    (d.movie.slices.map fun s ↦ s.event.crossingCount i j + s.event.crossingCount j i).sum / 2

theorem linkingMatrix_symm (d : SlicedSurgeryDiagram C m) (i j : Fin m) :
    d.linkingMatrix i j = d.linkingMatrix j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [linkingMatrix, ite_eq_right h, ite_eq_right (Ne.symm h), add_comm]

theorem linkingMatrix_isHermitian (d : SlicedSurgeryDiagram C m) :
    (d.linkingMatrix.map ((↑) : ℤ → ℝ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial, d.linkingMatrix_symm j i]

/-- The real signature computed from the same slices as the Kirby-color sum. -/
noncomputable def signature (d : SlicedSurgeryDiagram C m) : ℤ :=
  ∑ i : Fin m, let e := d.linkingMatrix_isHermitian.eigenvalues i
    if 0 < e then 1 else if e < 0 then -1 else 0

/-- The empty surgery link with the empty closed graph. -/
def empty (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C] :
    SlicedSurgeryDiagram C 0 where
  movie := .vertical []
  component i := Fin.elim0 i

@[simp]
theorem signature_empty : (empty C).signature = 0 := Finset.sum_of_isEmpty _

variable {K I : Type*} [CommRing K] [Fintype I] [BraidedCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

omit [Fintype I] in
@[simp]
theorem coloredValue_empty (F : TuraevColors K C I) (color : Fin 0 → I) :
    (empty C).coloredValue F color = 1 := by
  apply F.unitSchur.injective
  rw [map_one]
  exact (Equiv.ofBijective _ F.unitSchur).apply_symm_apply _

@[simp]
theorem kirbySum_empty (F : TuraevColors K C I) : (empty C).kirbySum F = 1 := by
  classical
  simp only [kirbySum, coloredValue_empty, Finset.prod_empty, Finset.univ_eq_empty, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul]

end SlicedSurgeryDiagram

end Turaev94.KirbyCalculus
