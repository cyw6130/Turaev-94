/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionValue
public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Juxtaposition
import Turaev94.RibbonGraphs.JuxtaposedSurface
import Turaev94.Providers.RibbonWordEvaluation

/-!
# Scalar of a juxtaposition of closed ribbon graphs

The tensor clause of ribbon-word completeness identifies the word of a split
union. On closed words the target tensor product multiplies the two scalars
of the tensor unit.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
  (F : TuraevColors K C I)

/-- A closed word realizing the class of a surgery projection computes its scalar. -/
theorem algebraMap_value_of_realizes
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord)
    {m : ℕ} {P : SurgeryPair C m} {color : Fin m → C} (p : ColoredSurgeryProjection P color)
    {w : RibbonWord ([] : List (SignedColor C)) []} (hw : w.Realizes p.whole.isotopyClass) :
    algebraMap K (End (𝟙_ C)) (p.value F) = End.of (evalWord w) := by
  obtain ⟨_, _, d, hd, he⟩ := hw
  rw [algebraMap_value]
  exact congrArg End.of (Providers.RibbonWordEvaluation.result
    (((complete p.sliced d).mp hd.symm).trans he))

private theorem evalWord_tensor_scalar {m : ℕ} {P : SurgeryPair C m} {b : Fin m → C}
    (p : ColoredSurgeryProjection P b) {w : RibbonWord ([] : List (SignedColor C)) []}
    {a : K} (ha : End.of (evalWord w) = algebraMap K (End (𝟙_ C)) a) :
    End.of (evalWord (w.tensor p.sliced.readWord)) = algebraMap K (End (𝟙_ C)) (a * p.value F) := by
  have left : evalWord w = a • 𝟙 (𝟙_ C) := congrArg End.asHom ha
  have right : evalWord p.sliced.readWord = p.value F • 𝟙 (𝟙_ C) :=
    congrArg End.asHom (p.algebraMap_value F).symm
  apply End.ext

  change (boundaryAppendIso [] []).hom ≫ (evalWord w ⊗ₘ evalWord p.sliced.readWord) ≫
    (boundaryAppendIso [] []).inv = (a * p.value F) • 𝟙 (𝟙_ C)
  rw [left, right]
  change (λ_ (𝟙_ C)).inv ≫ ((a • 𝟙 (𝟙_ C)) ⊗ₘ (p.value F • 𝟙 (𝟙_ C))) ≫
    (λ_ (𝟙_ C)).hom = _
  rw [tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.inv_hom_id, smul_smul, mul_comm (p.value F) a]

/-- Each word with known scalar admits a sliced juxtaposition with a given
surgery projection. Its evaluation is computed on the resulting drawing. -/
theorem exists_sliced_juxtaposition
    (present : ∀ w : RibbonWord ([] : List (SignedColor C)) [],
      ∃! g : RibbonGraphHom C [] [], w.Realizes g)
    (tensor : ∀ (u v : List (SignedColor C)) (f : RibbonWord [] []) (h : RibbonWord u v)
      (G : ColoredRibbonSurface C [] []) (H : ColoredRibbonSurface C u v)
      (g : RibbonGraphHom C ([] ++ u) ([] ++ v)),
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
        ((f.tensor h).Realizes g ↔ ∃ J : ColoredRibbonSurface C ([] ++ u) ([] ++ v),
          IsJuxtaposition G H J ∧ J.isotopyClass = g))
    {m : ℕ} {P : SurgeryPair C m} {b : Fin m → C} (p : ColoredSurgeryProjection P b)
    (w : RibbonWord ([] : List (SignedColor C)) []) {a : K}
    (ha : End.of (evalWord w) = algebraMap K (End (𝟙_ C)) a) :
    ∃ (G J H : ColoredRibbonSurface C [] []) (D : StandardProjection H) (d : D.SlicedProjection),
      w.Realizes G.isotopyClass ∧ IsJuxtaposition G p.whole J ∧ d.realization = J.isotopyClass ∧
      End.of d.evalDiagram = algebraMap K (End (𝟙_ C)) (a * p.value F) := by
  obtain ⟨g,hw,_⟩ := present w
  obtain ⟨G,rfl⟩ := Quotient.exists_rep g
  obtain ⟨J,hj⟩ := exists_juxtaposition G p.whole
  have hp : p.sliced.readWord.Realizes p.whole.isotopyClass :=
    ⟨p.whole,p.drawing,p.sliced,rfl,.refl _⟩
  obtain ⟨H,D,d,hd,he⟩ :=
    (tensor [] [] w p.sliced.readWord G p.whole _ hw hp).mpr ⟨J,hj,rfl⟩
  exact ⟨G,J,H,D,d,hw,hj,hd,(congrArg End.of (Providers.RibbonWordEvaluation.result he)).trans
    (evalWord_tensor_scalar F p ha)⟩

/-- A closed factor with scalar `a` multiplies the value of the other closed factor by `a`. -/
theorem value_eq_mul_of_isJuxtaposition
    (tensor : ∀ (u v : List (SignedColor C)) (f : RibbonWord [] []) (h : RibbonWord u v)
      (G : ColoredRibbonSurface C [] []) (H : ColoredRibbonSurface C u v)
      (g : RibbonGraphHom C ([] ++ u) ([] ++ v)),
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
        ((f.tensor h).Realizes g ↔ ∃ J : ColoredRibbonSurface C ([] ++ u) ([] ++ v),
          IsJuxtaposition G H J ∧ J.isotopyClass = g))
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord)
    {m n : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C n}
    {b : Fin m → C} {c : Fin n → C} (p : ColoredSurgeryProjection P b)
    (q : ColoredSurgeryProjection Q c) {G : ColoredRibbonSurface C [] []}
    {w : RibbonWord ([] : List (SignedColor C)) []} (hw : w.Realizes G.isotopyClass)
    {J : ColoredRibbonSurface C [] []} (hj : IsJuxtaposition G p.whole J)
    (hq : J.isotopyClass = q.whole.isotopyClass) {a : K}
    (ha : End.of (evalWord w) = algebraMap K (End (𝟙_ C)) a) :
    q.value F = a * p.value F := by
  have hp : p.sliced.readWord.Realizes p.whole.isotopyClass :=
    ⟨p.whole, p.drawing, p.sliced, rfl, .refl _⟩
  have h := (tensor [] [] w p.sliced.readWord G p.whole _ hw hp).mpr ⟨J, hj, hq⟩
  apply F.unitSchur.injective
  rw [algebraMap_value_of_realizes F complete q h]
  exact evalWord_tensor_scalar F p ha

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
