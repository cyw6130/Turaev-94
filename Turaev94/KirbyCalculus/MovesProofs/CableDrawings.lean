/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideWord
public import Turaev94.KirbyCalculus.InvarianceProofs.JuxtapositionValue
import Turaev94.Providers.RibbonWordEvaluation

/-!
# Closed geometric drawings of the slide resolution

Resolve a cable in a fixed exterior by domination. Each pair of bent coupons
has a sliced representative as an auxiliary colored graph. Its measured
operator enters the weighted sum, which equals the surgery value of the
straight closure in that exterior.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection RibbonWord TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]

/-- Sliced realizations of the auxiliary resolution coupons compute the
weighted value of the straight closure for any geometric surgery drawing
presented by that closure. -/
theorem exists_sliced_cableResolution (F : ModularCategory K C I)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord)
    (present : ∀ w : RibbonWord ([] : List (SignedColor C)) [], ∃! g, w.Realizes g)
    {m : ℕ} {P : SurgeryPair C m} {c : Fin m → C} (p : ColoredSurgeryProjection P c)
    (X : C) (k : I) {s : List (SignedColor C)} {t : I → List (SignedColor C)}
    (e : boundaryObject s ≅ F.obj k ⊗ Xᘁ) (v : ∀ j, boundaryObject (t j) ≅ F.obj j)
    {l l' r r' : List (SignedColor C)} (left : RibbonWord l l') (right : RibbonWord r r')
    (below : RibbonWord [] ((l ++ s) ++ r)) (above : RibbonWord ((l' ++ s) ++ r') [])
    (straight : ((RibbonWord.id s).withExterior left right below above).Realizes p.whole.isotopyClass) :
    ∃ (n : I → I → ℕ) (g : ∀ j k, Fin (n j k) → (F.obj j ⊗ X ⟶ F.obj k))
      (f : ∀ j k, Fin (n j k) → (F.obj k ⟶ F.obj j ⊗ X)),
      (∀ j, ∑ k, ∑ a, g j k a ≫ f j k a = 𝟙 (F.obj j ⊗ X)) ∧
      ∃ (G : (j : I) → Fin (n j k) → ColoredRibbonSurface C [] [])
        (D : ∀ j a, StandardProjection (G j a)) (d : ∀ j a, (D j a).SlicedProjection),
        (∀ j a, WordEquiv true (d j a).readWord
          ((cableResolutionWord K e (v j) (g j k a) (f j k a)).withExterior left right below above)) ∧
        ∑ j, F.colorDim j • ∑ a, (d j a).evalDiagram =
          (F.colorDim k * p.value F.toTuraevColors) • 𝟙 (𝟙_ C) := by
  obtain ⟨n,g,f,res⟩ := F.exists_cable_resolution X
  let w j a := (cableResolutionWord K e (v j) (g j k a) (f j k a)).withExterior left right below above
  have draw j a : ∃ (G : ColoredRibbonSurface C [] []) (D : StandardProjection G) (d : D.SlicedProjection),
      WordEquiv true d.readWord (w j a) := by
    obtain ⟨_,⟨G,D,d,_,eq⟩,_⟩ := present (w j a)
    exact ⟨G,D,d,eq⟩
  choose G D d eq using draw
  refine ⟨n,g,f,res,G,D,d,eq,?_⟩
  have op (j a) : (d j a).evalDiagram = evalWord (w j a) := Providers.RibbonWordEvaluation.result (eq j a)
  have target := congrArg End.asHom (algebraMap_value_of_realizes F.toTuraevColors complete p straight)
  change p.value F.toTuraevColors • 𝟙 (𝟙_ C) = _ at target
  simp only [op,w,← smul_smul,target]
  exact sum_colorDim_evalWord_cableResolution_in_context F X n g f res k e v left right below above

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
