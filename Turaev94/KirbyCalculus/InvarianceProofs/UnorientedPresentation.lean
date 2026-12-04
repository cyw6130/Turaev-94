/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.MarkedSlicing
public import Turaev94.KirbyCalculus.InvarianceProofs.ReorientedProjection
public import Turaev94.KirbyCalculus.InvarianceProofs.Reparametrization

/-!
# The Kirby sum under component reversal

A common marked slicing evaluates a component in either orientation by its
pivotal pairings. Arbitrary projections can be substituted on each side by
equal-framing comparison. The final permutation and dualization of the
assignments preserve the dimension weights.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti AnnularInterpretation
open scoped StrandMark

variable {C K I : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
  [CommRing K] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  {m n : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C n}

omit [RibbonCategory C] [Preadditive C] [MonoidalPreadditive C] in
private theorem exists_projection_of_interpretation {color : Fin n → C} (q : ColoredSurgeryProjection Q color)
    (labels : Fin m ≃ Fin n) (rev : Fin n → Bool) (r : Fin m → AngularReparametrization)
    (graph : P.graph = Q.graph)
    (curves : ∀ i t, Q.link.curve (labels i) (if rev (labels i) then -((r i).angle t) else (r i).angle t) =
      P.link.curve i t) (framings : ∀ i, Q.link.framing (labels i) = P.link.framing i)
    (paint : Fin n → C) (z : ∀ a, StrandDuality (q.whole.annulusColor a))
    (hr : (fun a ↦ (z a).reversed) = q.annulusReversals rev) (hc : (fun a ↦ (z a).color) = q.annulusColors paint)
    (d : (AnnularInterpretation.drawing z q.drawing).SlicedProjection) :
    ∃ p : ColoredSurgeryProjection P (paint ∘ labels), p.sliced.evalDiagram = d.evalDiagram := by
  have transfer {u v : Fin q.whole.surface.annuli → Bool} {b c : Fin q.whole.surface.annuli → C}
      (h : u = v) (j : b = c) (x : (q.drawing.changeAnnuli u b).SlicedProjection) :
      ∃ y : (q.drawing.changeAnnuli v c).SlicedProjection, y.evalDiagram = x.evalDiagram := by
    subst v; subst c
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := transfer hr hc d
  exact ⟨q.ofUnorientedReparametrization labels rev r graph curves framings paint y,hy⟩

private theorem value_eq_of_interpretation {color : Fin n → C} (q : ColoredSurgeryProjection Q color)
    (F : TuraevColors K C I)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G} {E : StandardProjection H}
      (d : D.SlicedProjection) (e : E.SlicedProjection), d.realization = e.realization → WordEquiv true d.readWord e.readWord)
    (mark : Nonempty (markedDrawing q.whole q.drawing).SlicedProjection)
    (labels : Fin m ≃ Fin n) (rev : Fin n → Bool) (r : Fin m → AngularReparametrization)
    (graph : P.graph = Q.graph)
    (curves : ∀ i t, Q.link.curve (labels i) (if rev (labels i) then -((r i).angle t) else (r i).angle t) =
      P.link.curve i t) (framings : ∀ i, Q.link.framing (labels i) = P.link.framing i)
    (paint : Fin n → C) (choices : ∀ j, if rev j then Nonempty (paint j ≅ (color j)ᘁ) else paint j = color j)
    (p : ColoredSurgeryProjection P (paint ∘ labels)) : p.value F = q.value F := by
  classical
  have chooseColor (a : Fin q.whole.surface.annuli) : ∃ v : StrandDuality (q.whole.annulusColor a),
      v.reversed = q.annulusReversals rev a ∧ v.color = q.annulusColors paint a := by
    obtain ⟨b | j,rfl⟩ := q.pieces.annuli.surjective a
    · exact ⟨.keep, by simp [annulusReversals, StrandDuality.reversed], by simp [annulusColors, StrandDuality.color]⟩
    · simp only [annulusReversals, annulusColors, Equiv.symm_apply_apply, Sum.elim_inr]
      cases hr : rev j
      · exact ⟨.keep, rfl, (q.matches_color j).trans (by simpa [hr] using choices j : paint j = color j).symm⟩
      · exact ⟨.reverse (paint j) ((by simpa [hr] using choices j : Nonempty (paint j ≅ (color j)ᘁ)).some ≪≫
          eqToIso (congrArg (fun X : C ↦ Xᘁ) (q.matches_color j).symm)), rfl, rfl⟩
  choose make mkRev mkColor using chooseColor
  obtain ⟨d⟩ := mark
  obtain ⟨a,b,hab⟩ := exists_slicedProjection_eval_eq make q.sliced.generic d
  obtain ⟨p',hp⟩ := exists_projection_of_interpretation q labels rev r graph curves framings paint make (funext mkRev) (funext mkColor) b
  let idAngle : AngularReparametrization := ⟨id, contDiff_id, by simp, fun _ ↦ rfl⟩
  have oldRev : (fun i ↦ ((unchanged q.whole) i).reversed) = q.annulusReversals (fun _ ↦ false) := by
    funext a
    obtain ⟨s | t,rfl⟩ := q.pieces.annuli.surjective a <;> simp [annulusReversals, StrandDuality.reversed]
  have oldColor : (fun i ↦ ((unchanged q.whole) i).color) = q.annulusColors color := by
    funext a
    obtain ⟨s | t,rfl⟩ := q.pieces.annuli.surjective a <;> simp [annulusColors, StrandDuality.color, q.matches_color]
  obtain ⟨q',hq⟩ := exists_projection_of_interpretation (P := Q) q (Equiv.refl _) (fun _ ↦ false)
    (fun _ ↦ idAngle) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) color (unchanged q.whole) oldRev oldColor a
  refine ((p.value_eq p' F complete).trans ?_).trans (q'.value_eq q F complete)
  apply F.unitSchur.injective
  rw [algebraMap_value, algebraMap_value, hp, hq, hab]

/-- Independent component reversals preserve the Kirby sum, using a completely
marked slicing of each chosen generic drawing. -/
theorem kirbySum_eq_of_markedSlicings [Fintype I] [DecidableEq I] (F : ModularCategory K C I)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G} {E : StandardProjection H}
      (d : D.SlicedProjection) (e : E.SlicedProjection), d.realization = e.realization → WordEquiv true d.readWord e.readWord)
    (mark : ∀ {G : ColoredRibbonSurface C [] []} (D : StandardProjection G),
      D.IsGeneric → Nonempty (markedDrawing G D).SlicedProjection)
    (P Q : SurgeryPair C m) (h : SameUnorientedPresentation P Q)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    kirbySum F.toTuraevFamily.toTuraevColors p = kirbySum F.toTuraevFamily.toTuraevColors q := by
  classical
  obtain ⟨labels,rev,r,geom⟩ := h.exists_reparametrizations
  rw [← kirbySum_reorient F labels rev q]
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (_ * ·)
  let paint := fun j ↦ F.obj (c (labels.symm j))
  let rev' := fun j ↦ rev (labels.symm j)
  let old := fun j ↦ if rev' j then F.dual (c (labels.symm j)) else c (labels.symm j)
  have eq : paint ∘ labels = F.obj ∘ c := funext fun i ↦ by simp [paint]
  have sub (x : ColoredSurgeryProjection P (F.obj ∘ c)) : ∃ y : ColoredSurgeryProjection P (paint ∘ labels),
      y.value F.toTuraevFamily.toTuraevColors = x.value F.toTuraevFamily.toTuraevColors := by
    rw [eq]
    exact ⟨x,rfl⟩
  obtain ⟨p',he⟩ := sub (p c)
  rw [← he]
  apply value_eq_of_interpretation (q old) _ complete (mark _ (q old).sliced.generic) labels rev' r h.1
    (fun i t ↦ by simpa only [rev', Equiv.symm_apply_apply] using (geom i).2 t)
    (fun i ↦ (geom i).1.symm) paint _ p'
  intro j
  by_cases hr : rev' j
  · change (if rev' j then Nonempty (paint j ≅ (F.obj (old j))ᘁ) else paint j = F.obj (old j))
    rw [ite_eq_left hr, show old j = F.dual (c (labels.symm j)) from ite_eq_left hr]
    exact ⟨reverseDownIso (F.dualIso _)⟩
  · simp [old, paint, hr, Function.comp_apply]

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
