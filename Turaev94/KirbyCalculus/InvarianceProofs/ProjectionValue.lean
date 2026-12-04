/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation
import Turaev94.Providers.RibbonWordEvaluation
import Turaev94.ModularCategories.ModularProofs.Fusion

/-!
# Evaluation and reindexing of colored surgery projections

The isotopy-to-word implication for closed graphs identifies the scalars of
slicings of ambient-isotopic colored surfaces. Reindexing the Kirby sum
permutes components and dualizes the selected colors as in Turaev II.2.2.1.
Over the zero ring equality of the sums holds for every reindexing.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

variable {m n : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C n}

/-- The value can be compared in the endomorphism ring of the tensor unit. -/
@[simp]
theorem algebraMap_value (F : TuraevColors K C I) {c : Fin m → C}
    (p : ColoredSurgeryProjection P c) :
    algebraMap K (End (𝟙_ C)) (p.value F) = End.of p.sliced.evalDiagram :=
  (Equiv.ofBijective _ F.unitSchur).apply_symm_apply _

/-- Word equivalence suffices for equality of surgery evaluations. -/
theorem value_eq_of_wordEquiv (F : TuraevColors K C I) {c : Fin m → C} {b : Fin n → C}
    (p : ColoredSurgeryProjection P c) (q : ColoredSurgeryProjection Q b)
    (h : WordEquiv true p.sliced.readWord q.sliced.readWord) : p.value F = q.value F := by
  apply F.unitSchur.injective
  rw [algebraMap_value, algebraMap_value]
  exact congrArg End.of (Providers.RibbonWordEvaluation.result h)

/-- Isotopy of the whole colored surfaces identifies their values under closed completeness. -/
theorem value_eq_of_ambientIsotopic (F : TuraevColors K C I)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization → WordEquiv true d.readWord e.readWord)
    {c : Fin m → C} {b : Fin n → C}
    (p : ColoredSurgeryProjection P c) (q : ColoredSurgeryProjection Q b)
    (h : AmbientIsotopic p.whole q.whole) : p.value F = q.value F :=
  value_eq_of_wordEquiv F p q (complete p.sliced q.sliced h.isotopyClass_eq)

/-- The two closed-graph clauses assign a unique scalar to each isotopy class of
already colored closed ribbon surfaces, characterized by all its sliced drawings. -/
theorem existsUnique_value_of_closed_completeness (F : TuraevColors K C I)
    (generic : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization → WordEquiv true d.readWord e.readWord)
    (g : RibbonGraphHom C [] []) :
    ∃! x : K, ∀ (H : ColoredRibbonSurface C [] []) (D : StandardProjection H)
      (d : D.SlicedProjection), d.realization = g →
        algebraMap K (End (𝟙_ C)) x = End.of d.evalDiagram := by
  obtain ⟨G,rfl⟩ := Quotient.exists_rep g
  obtain ⟨H,D,d,hd⟩ := generic G
  obtain ⟨x,hx⟩ := F.unitSchur.surjective (End.of d.evalDiagram)
  refine ⟨x, ?_, fun y hy ↦ F.unitSchur.injective ((hy H D d hd).trans hx.symm)⟩
  intro H' E e he
  exact hx.trans (congrArg End.of (Providers.RibbonWordEvaluation.result
    (complete d e (hd.trans he.symm))))

variable [Fintype I] [DecidableEq I]

/-- The change of a color assignment when the components are relabeled and some
directions reversed. The dual labels form an involution over a nontrivial ring. -/
def reorientColors [Nontrivial K] (F : ModularCategory K C I) (labels : Fin m ≃ Fin n)
    (reverse : Fin m → Bool) : (Fin m → I) ≃ (Fin n → I) :=
  labels.piCongr fun i ↦ if reverse i then (⟨F.dual, F.dual, F.dual_dual, F.dual_dual⟩ : I ≃ I)
    else Equiv.refl I

@[simp]
theorem reorientColors_apply [Nontrivial K] (F : ModularCategory K C I)
    (labels : Fin m ≃ Fin n) (reverse : Fin m → Bool) (c : Fin m → I) (i : Fin m) :
    reorientColors F labels reverse c (labels i) = if reverse i then F.dual (c i) else c i := by
  unfold reorientColors
  rw [Equiv.piCongr_apply_apply]
  cases reverse i <;> rfl

/-- The dimension weight of the whole coloring survives relabeling and dualization. -/
theorem prod_colorDim_reorientColors [Nontrivial K] (F : ModularCategory K C I)
    (labels : Fin m ≃ Fin n) (reverse : Fin m → Bool) (c : Fin m → I) :
    ∏ j, F.colorDim (reorientColors F labels reverse c j) = ∏ i, F.colorDim (c i) := by
  rw [← labels.prod_comp (fun j ↦ F.colorDim (reorientColors F labels reverse c j))]
  apply Finset.prod_congr rfl
  intro i _
  rw [reorientColors_apply]
  cases reverse i <;> simp only [Bool.false_eq_true, ↓reduceIte, F.colorDim_dual]

/-- Reindexing the sum by the orientation choices can be done over any ground ring. -/
theorem kirbySum_reorient (F : ModularCategory K C I) (labels : Fin m ≃ Fin n)
    (reverse : Fin m → Bool)
    (p : (c : Fin n → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    ∑ c : Fin m → I, (∏ i, F.colorDim (c i)) *
      (p (fun j ↦ if reverse (labels.symm j) then F.dual (c (labels.symm j))
        else c (labels.symm j))).value F.toTuraevFamily.toTuraevColors =
      kirbySum F.toTuraevFamily.toTuraevColors p := by
  classical
  nontriviality K
  let e := reorientColors F labels reverse
  apply Fintype.sum_equiv e
  intro c
  have hc : (fun j ↦ if reverse (labels.symm j) then F.dual (c (labels.symm j))
      else c (labels.symm j)) = e c := by
    funext j
    obtain ⟨i,rfl⟩ := labels.surjective j
    rw [labels.symm_apply_apply, reorientColors_apply]
  rw [hc, prod_colorDim_reorientColors]

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
