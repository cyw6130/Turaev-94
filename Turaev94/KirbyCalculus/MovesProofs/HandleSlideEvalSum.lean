/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideEvalTrace
public import Turaev94.KirbyCalculus.MovesProofs.SlideColors
import all Turaev94.KirbyCalculus.MovesProofs.SlideColors

/-!
# Summing straight and bent cut evaluations over all surgery components

At fixed spectator and moving colors, apply the trace identity in the
stationary color. The component permutation and the dimension weights then
recover the unnormalized Kirby sums appearing in the move criterion.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs TauCeti ColoredSurgeryProjection

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  [Fintype I] [DecidableEq I] {m : ℕ} {P Q : SurgeryPair C m}

/-- Comparing the two actual closed word evaluations with the straight and
bent traces of one natural exterior implies equality of the raw Kirby sums.
The exterior and the directed moving color may depend on every color away
from the stationary component. -/
theorem HandleSlide.kirbySum_eq_of_trace_closures (h : HandleSlide P Q) (F : ModularCategory K C I)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c))
    (ext : ∀ b : {i : Fin m // i ≠ h.stationary} → I,
      let color (j : I) := (Equiv.funSplitAt h.stationary I).symm (j,b)
      ∃ (X : C) (T : tensorRight (Xᘁ) ⟶ tensorRight (Xᘁ)),
        (∀ k, (p (color k)).sliced.evalDiagram = ribbonTrace (T.app (F.obj k))) ∧
        ∀ j, (q (color j ∘ h.components.symm)).sliced.evalDiagram =
          ribbonTrace (cableCupEquiv K (F.obj j) X (F.obj j ⊗ X) (𝟙 _) ≫
            T.app (F.obj j ⊗ X) ≫ cableCapEquiv K (F.obj j) X (F.obj j ⊗ X) (𝟙 _))) :
    kirbySum F.toTuraevColors p = kirbySum F.toTuraevColors q := by
  classical
  let e := h.components.arrowCongr (Equiv.refl I)
  unfold kirbySum
  rw [← e.sum_comp (fun c ↦ (∏ i, F.colorDim (c i)) * (q c).value F.toTuraevColors)]
  have weight (c : Fin m → I) : ∏ i, F.colorDim (e c i) = ∏ i, F.colorDim (c i) := by
    rw [← h.components.prod_comp (fun i ↦ F.colorDim (e c i))]
    simp [e,Equiv.arrowCongr]
  simp only [weight]
  rw [sum_colorings_at F.toTuraevColors h.stationary (fun c ↦ (p c).value F.toTuraevColors),
    sum_colorings_at F.toTuraevColors h.stationary (fun c ↦ (q (e c)).value F.toTuraevColors)]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  let color (j : I) := (Equiv.funSplitAt h.stationary I).symm (j,b)
  obtain ⟨X,T,straight,bent⟩ := ext b
  let read := (Equiv.ofBijective _ F.unitSchur).symm
  have old (k) : (p (color k)).value F.toTuraevColors = F.scalarTrace (T.app (F.obj k)) :=
    congrArg (fun z ↦ read (End.of z)) (straight k)
  have new (j) : (q (e (color j))).value F.toTuraevColors =
      F.scalarTrace (cableCupEquiv K (F.obj j) X (F.obj j ⊗ X) (𝟙 _) ≫
        T.app (F.obj j ⊗ X) ≫ cableCapEquiv K (F.obj j) X (F.obj j ⊗ X) (𝟙 _)) :=
    congrArg (fun z ↦ read (End.of z)) (bent j)
  change (∑ k, F.colorDim k * (p (color k)).value _) = ∑ j, F.colorDim j * (q (e (color j))).value _
  simp only [old,new]
  exact (F.sum_colorDim_scalarTrace_bent_cable X T).symm

end Turaev94.KirbyCalculus
