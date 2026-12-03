/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.ReshetikhinTuraev.SurgerySum

/-!
# Colored braid evaluation
Right-associated strand tensors include a terminal tensor unit. Each letter acts
by the positive braiding or the inverse reversed braiding on its adjacent pair.
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory MonoidalCategory TauCeti BraidGroup

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Tensor the list of strand objects from right to left. -/
def strandTensor : {n : ℕ} → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | n + 1, V => V 0 ⊗ strandTensor (n := n) (fun j ↦ V j.succ)

/-- Evaluate one signed elementary crossing at any adjacent position. -/
def adjacentCrossing : {n : ℕ} → (V : Fin (n + 1) → C) → (i : Fin n) → ℤˣ →
    (strandTensor V ⟶ strandTensor (V ∘ Equiv.swap i.castSucc i.succ))
  | 0, _, i, _ => i.elim0
  | n + 1, V, i, ε => by
    induction i using Fin.cases with
    | zero =>
      let Z := strandTensor (n := n) (fun j ↦ V j.succ.succ)
      let cross : V 0 ⊗ V 1 ⟶ V 1 ⊗ V 0 :=
        if ε = 1 then (β_ (V 0) (V 1)).hom else (β_ (V 1) (V 0)).inv
      refine (α_ (V 0) (V 1) Z).inv ≫ cross ▷ Z ≫ (α_ (V 1) (V 0) Z).hom ≫ eqToHom ?_
      dsimp only [strandTensor, Function.comp_apply, Z]
      have swap_tail (r : Fin n) : Equiv.swap (0 : Fin (n + 2)) 1 r.succ.succ = r.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
          intro h
          exact Fin.succ_ne_zero r (Fin.succ_inj.mp h))
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
        Equiv.swap_apply_right, swap_tail]
    | succ j =>
      refine V 0 ◁ adjacentCrossing (fun r ↦ V r.succ) j ε ≫ eqToHom ?_
      change (V 0 ⊗ strandTensor (fun r ↦ V ((Equiv.swap j.castSucc j.succ r).succ))) =
        V (Equiv.swap j.succ.castSucc j.succ.succ 0) ⊗ strandTensor
          (fun r ↦ V (Equiv.swap j.succ.castSucc j.succ.succ r.succ))
      rw [← Fin.succ_castSucc, Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero j.castSucc).symm (Fin.succ_ne_zero _).symm]
      exact congrArg (fun label ↦ V 0 ⊗ strandTensor label) (funext fun r ↦
        congrArg V ((Fin.succ_injective _).map_swap j.castSucc j.succ r))

theorem perm_signed_generator {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) :
    permHom n (sigma i ^ ε.val) = transposition i := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;>
    simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, map_inv, permHom_sigma,
      transposition_eq_swap, Equiv.swap_inv]

/-- Evaluate a colored word as a morphism to its permuted strand tensor. -/
def coloredBraidMap {n : ℕ} (w : BraidWord n) (V : Fin n → C) :
    strandTensor V ⟶ strandTensor (V ∘ permHom n (BraidWord.toBraid (n := n) w)) := by
  induction w generalizing V with
  | nil =>
    simpa only [BraidWord.toBraid_nil, map_one, Equiv.Perm.coe_one, Function.comp_id]
      using 𝟙 (strandTensor V)
  | cons l w ih =>
    cases n with
    | zero => exact l.1.elim0
    | succ m =>
      rw [BraidWord.toBraid_cons, map_mul, perm_signed_generator,
        transposition_eq_swap_castSucc_succ]
      exact adjacentCrossing V l.1 l.2 ≫ ih (V ∘ Equiv.swap l.1.castSucc l.1.succ)

/-- Coloring cycles identifies the output tensor with the input tensor. -/
def coloredClosureEnd {n : ℕ} (w : BraidWord n) (V : ClosureComponent (n := n) w → C) :
    let label := fun i : Fin n ↦ V (Quotient.mk _ i)
    strandTensor label ⟶ strandTensor label := by
  intro label
  refine coloredBraidMap w label ≫ eqToHom (congrArg strandTensor ?_)
  funext i
  exact congrArg V (Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left))

namespace TuraevFamily

variable {K I : Type*} [CommRing K] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I]

/-- Kirby sum of a framed braid closure evaluated in the given ribbon category. -/
noncomputable def framedBraidSum (F : TuraevFamily K C I) {n : ℕ} (w : BraidWord n)
    (f : ClosureComponent (n := n) w → ℤ) : K :=
  braidClosureSum (n := n) w f F.colorDim F.twistUnit fun color ↦
    F.scalarTrace (coloredClosureEnd (n := n) w (F.obj ∘ color))

/-- Normalize the categorical sum using the linking matrix extracted from the same
word and absolute framings. The enumeration includes every fixed strand orbit. -/
noncomputable def framedBraidSurgeryValue (F : TuraevFamily K C I) (R : F.RankChoice)
    (hΔ : IsUnit (F.framedUnknotSum (-1))) (hD : IsUnit R.D) {n m : ℕ}
    (w : BraidWord n) (e : Fin m ≃ ClosureComponent (n := n) w)
    (f : ClosureComponent (n := n) w → ℤ) : K :=
  surgeryInvariant hΔ.unit hD.unit (braidLinkingMatrix (n := n) w e f)
    (braidLinkingMatrix_isHermitian (n := n) w e f) (F.framedBraidSum (n := n) w f)

end TuraevFamily

end QuantumTopology
