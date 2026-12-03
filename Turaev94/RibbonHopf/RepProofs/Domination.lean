/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonHopf.QuotientProofs.TraceIdeal
public import Turaev94.RibbonHopf.QuotientProofs.Ribbon
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Finite color resolutions in the trace quotient
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

variable {C I : Type*} [Category* C] [Preadditive C] {V : I → C} {X Y : C}

/-- Domination by a specified family, with repeated summands allowed. -/
def DominatedBy (V : I → C) (X : C) : Prop :=
  ∃ (n : ℕ) (s : Fin n → I) (g : ∀ i, X ⟶ V (s i)) (f : ∀ i, V (s i) ⟶ X),
    ∑ i, g i ≫ f i = 𝟙 X

namespace DominatedBy

theorem of_sum {ι : Type*} [Fintype ι] (s : ι → I)
    (g : ∀ i, X ⟶ V (s i)) (f : ∀ i, V (s i) ⟶ X) (h : ∑ i, g i ≫ f i = 𝟙 X) :
    DominatedBy V X := by
  classical
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, s ∘ e, fun j => g (e j), fun j => f (e j), (e.sum_comp (fun j => g j ≫ f j)).trans h⟩

theorem trans {J : Type*} {W : J → C} (h : DominatedBy W X)
    (hW : ∀ j, DominatedBy V (W j)) : DominatedBy V X := by
  classical
  obtain ⟨n, s, g, f, hx⟩ := h
  choose m t p q ht using hW
  refine of_sum (ι := (j : Fin n) × Fin (m (s j))) (fun i => t _ i.2)
    (fun i => g i.1 ≫ p _ i.2) (fun i => q _ i.2 ≫ f i.1) ?_
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ j, g j ≫ (∑ k, p (s j) k ≫ q (s j) k) ≫ f j := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = _ := by simpa only [ht, Category.id_comp] using hx

variable [MonoidalCategory C] [MonoidalPreadditive C]

theorem tensor (hX : DominatedBy V X) (hY : DominatedBy V Y)
    (hV : ∀ i j, DominatedBy V (V i ⊗ V j)) : DominatedBy V (X ⊗ Y) := by
  classical
  obtain ⟨n, s, g, f, hx⟩ := hX
  obtain ⟨m, t, p, q, hy⟩ := hY
  refine DominatedBy.trans (W := fun ij : I × I => V ij.1 ⊗ V ij.2) ?_ (fun ij => hV _ _)
  apply of_sum (V := fun ij : I × I => V ij.1 ⊗ V ij.2) (ι := Fin n × Fin m) (fun i => (s i.1, t i.2))
    (fun i => g i.1 ⊗ₘ p i.2) (fun i => f i.1 ⊗ₘ q i.2)
  rw [Fintype.sum_prod_type]
  simp only [tensorHom_comp_tensorHom]
  simp only [tensorHom_def, ← Preadditive.comp_sum,
    ← whiskerLeft_sum, hy, whiskerLeft_id, Category.comp_id, ← sum_whiskerRight, hx, id_whiskerRight]

theorem rightDual [RigidCategory C] (hX : DominatedBy V X)
    (hV : ∀ i, ∃ j, Nonempty (V j ≅ (V i)ᘁ)) : DominatedBy V Xᘁ := by
  classical
  obtain ⟨n, s, g, f, hx⟩ := hX
  choose t e using hV
  let d (i : I) := (e i).some
  refine ⟨n, t ∘ s, fun i => (f i)ᘁ ≫ (d _).inv, fun i => (d _).hom ≫ (g i)ᘁ, ?_⟩
  let mate : (X ⟶ X) →+ (Xᘁ ⟶ Xᘁ) :=
    { toFun := fun a => aᘁ, map_zero' := rightAdjointMate_zero, map_add' := rightAdjointMate_add }
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate] using
    (show ∑ i, (g i ≫ f i)ᘁ = 𝟙 Xᘁ from
      (map_sum mate _ _).symm.trans ((congrArg mate hx).trans rightAdjointMate_id))

end DominatedBy

variable [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
  [RibbonCategory C] [MonoidalPreadditive C]

/-- A color resolution modulo negligible maps is an exact resolution in the quotient. -/
theorem quasidominatedBy_iff_dominatedBy :
    let π := toMonoidalQuotient (negligibleMonoidalIdeal C)
    QuasidominatedBy V X ↔ DominatedBy (π.obj ∘ V) (π.obj X) := by
  let π := toMonoidalQuotient (negligibleMonoidalIdeal C)
  constructor
  · rintro ⟨n, s, g, f, h⟩
    refine ⟨n, s, fun i => π.map (g i), fun i => π.map (f i), ?_⟩
    simp only [← Functor.map_comp, ← Functor.map_sum]
    exact (((negligibleIdeal C).quotientFunctor_map_eq_iff.mpr h).symm).trans (π.map_id X)
  · rintro ⟨n, s, g, f, h⟩
    choose p hp using fun i => π.map_surjective (g i)
    choose q hq using fun i => π.map_surjective (f i)
    refine ⟨n, s, p, q, (negligibleIdeal C).quotientFunctor_map_eq_iff.mp ?_⟩
    change π.map (𝟙 X) = π.map (∑ i, p i ≫ q i)
    rw [π.map_id, π.map_sum]
    simpa only [π.map_comp, hp, hq] using h.symm

end Turaev94
