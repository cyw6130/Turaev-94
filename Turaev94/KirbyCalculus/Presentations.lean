/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.SurgeryPair
public import Turaev94.RibbonGraphs.Elementary
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Standard surgery diagrams

The empty link presents the oriented three-sphere. The planar round unknot
with coefficient zero presents the product of the circle and the two-sphere.
With coefficient n ≥ 2 it presents the lens space L(n,1) in the convention of II.2.2.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.FramedLinkDiagram

open Set

/-- The empty surgery diagram for the three-sphere. -/
def empty : FramedLinkDiagram 0 where
  plane := Fin.elim0
  depth := Fin.elim0
  smooth_plane i := Fin.elim0 i
  smooth_depth i := Fin.elim0 i
  periodic_plane i := Fin.elim0 i
  periodic_depth i := Fin.elim0 i
  regular i := Fin.elim0 i
  embedded := fun {a} ↦ Fin.elim0 a.1
  double_points a := Fin.elim0 a.1
  transverse p := Fin.elim0 p.1.1
  finite_crossings := Set.toFinite _
  framing := Fin.elim0

/-- Polar angle on the chosen half-open period parametrizes the round diagram injectively. -/
theorem round_injective :
    Function.Injective (fun p : LinkParameter 1 ↦ circleMap 0 1 p.2) := by
  intro a b h
  apply Prod.ext (Subsingleton.elim _ _)
  apply Subtype.ext
  exact injOn_circleMap_of_abs_sub_le' one_ne_zero (by rw [sub_zero]) a.2.property b.2.property h

/-- The positively oriented planar round unknot with absolute integral framing n. -/
noncomputable def framedUnknot (n : ℤ) : FramedLinkDiagram 1 where
  plane _ := circleMap 0 1
  depth _ _ := 0
  smooth_plane _ := contDiff_circleMap _ _
  smooth_depth _ := contDiff_const
  periodic_plane _ := periodic_circleMap _ _
  periodic_depth _ _ := rfl
  regular _ _ := deriv_circleMap_ne_zero one_ne_zero
  embedded := by
    intro a b h
    exact round_injective (Complex.ext (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.2) h))
  double_points _ _ _ hab h _ := (hab (round_injective h)).elim
  transverse _ h := (lt_irrefl 0 h.2).elim
  finite_crossings := Set.finite_empty.subset fun _ h ↦ (lt_irrefl 0 h.2).elim
  framing _ := n

@[simp]
theorem linkingMatrix_framedUnknot (n : ℤ) (i j : Fin 1) :
    (framedUnknot n).linkingMatrix i j = n := by
  rw [Subsingleton.elim j i, linkingMatrix_diag]
  rfl

@[simp]
theorem signature_empty : empty.signature = 0 := Finset.sum_of_isEmpty _

/-- The sign contributed by a single component is the sign of its absolute framing. -/
@[simp]
theorem signature_framedUnknot (n : ℤ) :
    (framedUnknot n).signature = if 0 < n then 1 else if n < 0 then -1 else 0 := by
  have h := (framedUnknot n).linkingMatrix_isHermitian.trace_eq_sum_eigenvalues
  simp [Matrix.trace, Matrix.diag, Matrix.map_apply] at h
  simp [signature, ← h]
  rfl

end Turaev94.KirbyCalculus.FramedLinkDiagram

namespace Turaev94.KirbyCalculus.SurgeryPair

open CategoryTheory RibbonGraphs

variable (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- A framed surgery link with the empty closed colored graph. -/
noncomputable def withEmptyGraph {m : ℕ} (D : FramedLinkDiagram m) : SurgeryPair C m where
  link := D
  graph := (verticalTangle ([] : List (SignedColor C))).val
  disjoint := by
    apply Set.disjoint_left.mpr
    intro x _ hx
    have h := (mem_verticalPieces _ x).mp hx
    obtain ⟨i, _⟩ := h.1
    exact i.elim0

/-- The empty surgery presentation of the oriented three-sphere. -/
noncomputable def sphere : SurgeryPair C 0 := withEmptyGraph C FramedLinkDiagram.empty

/-- Zero surgery on the unknot presents the circle times the two-sphere. -/
noncomputable def circleTimesSphere : SurgeryPair C 1 :=
  withEmptyGraph C (FramedLinkDiagram.framedUnknot 0)

/-- The single-component surgery presentation of the lens space L(n,1) in II.2.2. -/
noncomputable def lensSpace (n : ℕ) (_ : 2 ≤ n) : SurgeryPair C 1 :=
  withEmptyGraph C (FramedLinkDiagram.framedUnknot n)

end Turaev94.KirbyCalculus.SurgeryPair
