/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Entries of the surgery form under a handle slide

Two components disjoint from the moving index keep exactly their mixed
crossings. The prescribed change of the moving framing is the diagonal
entry of the integral elementary congruence.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory Matrix Set

variable {m : ℕ}

/-- Crossings between two given parametrized components only depend on their
spatial curves, even when other components change. -/
theorem FramedLinkDiagram.overcrossingSum_eq_of_curves_eq {n : ℕ}
    {P : FramedLinkDiagram m} {Q : FramedLinkDiagram n}
    {i j : Fin m} {k l : Fin n}
    (hi : ∀ t, Q.curve k t = P.curve i t) (hj : ∀ t, Q.curve l t = P.curve j t) :
    Q.overcrossingSum k l = P.overcrossingSum i j := by
  classical
  have plane {a : Fin n} {b : Fin m} (h : ∀ t, Q.curve a t = P.curve b t) :
      Q.plane a = P.plane b := funext fun t ↦
    Complex.ext (congrArg Prod.fst (h t)) (congrArg (fun x : RibbonGraphs.Space ↦ x.2.2) (h t))
  have depth {a : Fin n} {b : Fin m} (h : ∀ t, Q.curve a t = P.curve b t) :
      Q.depth a = P.depth b := funext fun t ↦
    neg_inj.mp (congrArg (fun x : RibbonGraphs.Space ↦ x.2.1) (h t))
  have cross (t u : Set.Ico (0 : ℝ) (2 * Real.pi)) :
      ((k,t),(l,u)) ∈ Q.crossings ↔ ((i,t),(j,u)) ∈ P.crossings := by
    change (_ = _ ∧ _ < _) ↔ (_ = _ ∧ _ < _)
    simp only [LinkProjection.projected, plane hi, plane hj, depth hi, depth hj]
  simp only [overcrossingSum, ← Finset.sum_filter]
  apply Finset.sum_bij (fun p _ ↦ ((i,p.1.2),(j,p.2.2)))
  · rintro ⟨⟨a,t⟩,⟨b,u⟩⟩ hp
    obtain ⟨hc,rfl,rfl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨P.finite_crossings.mem_toFinset.mpr
      ((cross t u).mp (Q.finite_crossings.mem_toFinset.mp hc)),rfl,rfl⟩
  · rintro ⟨⟨a,t⟩,⟨b,u⟩⟩ hp ⟨⟨a',t'⟩,⟨b',u'⟩⟩ hp' he
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hp'
    exact Prod.ext (Prod.ext ha.symm (congrArg (fun x ↦ x.1.2) he))
      (Prod.ext hb.symm (congrArg (fun x ↦ x.2.2) he))
  · rintro ⟨⟨a,t⟩,⟨b,u⟩⟩ hp
    obtain ⟨hc,rfl,rfl⟩ := Finset.mem_filter.mp hp
    exact ⟨((k,t),(l,u)),Finset.mem_filter.mpr ⟨Q.finite_crossings.mem_toFinset.mpr
      ((cross t u).mpr (P.finite_crossings.mem_toFinset.mp hc)),rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨a,t⟩,⟨b,u⟩⟩ hp
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hp
    simp only [LinkProjection.tangentDet, plane hi, plane hj]
    rfl

/-- Two disjoint projected components have no overcrossings in either direction. -/
theorem FramedLinkDiagram.overcrossingSum_eq_zero_of_projected_ne {n : ℕ} (L : FramedLinkDiagram n)
    (i j : Fin n) (apart : ∀ t u : Ico (0:ℝ) (2*Real.pi), L.plane i t ≠ L.plane j u) :
    L.overcrossingSum i j = 0 := by
  classical
  apply Finset.sum_eq_zero
  rintro ⟨⟨k,t⟩,⟨l,u⟩⟩ hp
  split
  · next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      exact (apart t u (L.finite_crossings.mem_toFinset.mp hp).1).elim
  · rfl

/-- Distinct components with disjoint projected images have mixed linking number zero. -/
theorem FramedLinkDiagram.linkingMatrix_eq_zero_of_disjoint_plane (L : FramedLinkDiagram m)
    {i j : Fin m} (ne : i ≠ j) (disj : Disjoint (range (L.plane i)) (range (L.plane j))) :
    L.linkingMatrix i j = 0 := by
  have apart (t u : Ico (0:ℝ) (2*Real.pi)) : L.plane i t ≠ L.plane j u := fun e ↦
    disjoint_left.mp disj ⟨t,rfl⟩ ⟨u,e.symm⟩
  rw [linkingMatrix,ite_eq_right ne,L.overcrossingSum_eq_zero_of_projected_ne _ _ apart,
    L.overcrossingSum_eq_zero_of_projected_ne _ _ (fun t u ↦ (apart u t).symm)]
  decide

namespace HandleSlide

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {P Q : SurgeryPair C m} (h : HandleSlide P Q)

/-- The principal submatrix away from the moving label survives the slide. -/
theorem linkingMatrix_eq_of_ne_moving {i j : Fin m} (hi : i ≠ h.moving) (hj : j ≠ h.moving) :
    Q.link.linkingMatrix (h.components i) (h.components j) = P.link.linkingMatrix i j := by
  by_cases he : i = j
  · subst j
    simpa only [FramedLinkDiagram.linkingMatrix_diag] using h.other_framings i hi
  · simp only [FramedLinkDiagram.linkingMatrix, h.components.injective.eq_iff, he, ↓reduceIte,
      FramedLinkDiagram.overcrossingSum_eq_of_curves_eq (h.curves_eq i hi) (h.curves_eq j hj),
      FramedLinkDiagram.overcrossingSum_eq_of_curves_eq (h.curves_eq j hj) (h.curves_eq i hi)]

/-- The moving diagonal is obtained by adding the stationary row and column
with the orientation sign of the parallel copy. -/
theorem linkingMatrix_moving_moving :
    let ε : ℤ := if h.sameDirection then 1 else -1
    let E := transvection h.moving h.stationary ε
    Q.link.linkingMatrix (h.components h.moving) (h.components h.moving) =
      (E * P.link.linkingMatrix * E.transpose) h.moving h.moving := by
  dsimp only
  rw [FramedLinkDiagram.linkingMatrix_diag, h.new_framing]
  have tr (ε : ℤ) : (transvection h.moving h.stationary ε).transpose =
      transvection h.stationary h.moving ε := by simp [transvection]
  rw [tr, mul_transvection_apply_same, transvection_mul_apply_same, transvection_mul_apply_same,
    P.link.linkingMatrix_symm h.stationary h.moving]
  simp only [FramedLinkDiagram.linkingMatrix_diag]
  cases h.sameDirection <;> dsimp <;> ring

end HandleSlide
end Turaev94.KirbyCalculus
