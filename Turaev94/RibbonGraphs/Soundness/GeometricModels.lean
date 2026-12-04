/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeometricEvaluation
public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Geometric representatives built from the ribbon generators

The graph part of I.2.3 specifies the isotopy class of each identity, stack,
and juxtaposition. These specifications identify the value of any expression
with every surface assembled from its elementary representatives.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory RibbonGraphs

universe u v

/-- The category, tensor, and geometric specifications for graphs in Turaev I.2.3. -/
structure RibbonGraphCategoryData (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] where
  [category : Category.{max u v} (RibbonGraphCat C)]
  same : ∀ s t : RibbonGraphCat C, category.toQuiver.Hom s t = RibbonGraphHom C s t
  vertical : ∀ s, cast (same s s).symm (verticalTangle s).val.isotopyClass = 𝟙 s
  stack : ∀ {r s t} (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t),
    (∃ K, Nonempty (StackedRepresentative G H K)) ∧
    ∀ K, Nonempty (StackedRepresentative G H K) →
      cast (same r t).symm K.isotopyClass =
        cast (same r s).symm G.isotopyClass ≫ cast (same s t).symm H.isotopyClass
  [monoidal : MonoidalCategory (RibbonGraphCat C)]
  unit : 𝟙_ (RibbonGraphCat C) = ([] : List (SignedColor C))
  append : ∀ s t : RibbonGraphCat C, s ⊗ t = (List.append s t : List (SignedColor C))
  unitors : ∀ s : RibbonGraphCat C, HEq (λ_ s).hom (𝟙 s) ∧ HEq (ρ_ s).hom (𝟙 s)
  assoc : ∀ r s t : RibbonGraphCat C, HEq (α_ r s t).hom (𝟙 (show RibbonGraphCat C from List.append (List.append r s) t))
  juxtaposition : ∀ {r s t w} (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C t w),
    (∃ K, IsJuxtaposition G H K) ∧ ∀ K, IsJuxtaposition G H K →
      HEq (cast (same (r ++ t) (s ++ w)).symm K.isotopyClass)
        (cast (same r s).symm G.isotopyClass ⊗ₘ cast (same t w).symm H.isotopyClass)

/-- Existence of the specified strict monoidal category of colored graphs. -/
abbrev HasRibbonGraphCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Prop := Nonempty (RibbonGraphCategoryData C)

namespace RibbonWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A surface assembled from the specified embedded generators, up to relative ambient isotopy. -/
inductive GeometricModel : {s t : List (SignedColor C)} →
    RibbonWord s t → ColoredRibbonSurface C s t → Prop
  | vertical (s) : GeometricModel (.id s) (verticalTangle s).val
  | generator {s t} (g : RibbonGenerator s t) :
      GeometricModel (.ofGenerator g) g.geometricRepresentative
  | comp : GeometricModel f G → GeometricModel g H → Nonempty (StackedRepresentative G H K) →
      GeometricModel (f.comp g) K
  | tensor : GeometricModel f G → GeometricModel g H → IsJuxtaposition G H K →
      GeometricModel (f.tensor g) K
  | isotopy : GeometricModel w G → AmbientIsotopic G H → GeometricModel w H

variable {s t : List (SignedColor C)}

/-- Every word has a model, using the existence clauses of I.2.3 at each internal node. -/
theorem exists_geometricModel (h : HasRibbonGraphCategory C) (w : RibbonWord s t) :
    ∃ G, GeometricModel w G := by
  obtain ⟨M⟩ := h
  induction w with
  | id s => exact ⟨_, .vertical s⟩
  | ofGenerator g => exact ⟨_, .generator g⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨G, hf⟩ := ih₁
    obtain ⟨H, hg⟩ := ih₂
    obtain ⟨K, hk⟩ := (M.stack G H).1
    exact ⟨K, .comp hf hg hk⟩
  | tensor _ _ ih₁ ih₂ =>
    obtain ⟨G, hf⟩ := ih₁
    obtain ⟨H, hg⟩ := ih₂
    obtain ⟨K, hk⟩ := (M.juxtaposition G H).1
    exact ⟨K, .tensor hf hg hk⟩

/-- Evaluation of an assembled model, including surfaces isotopic to the chosen assemblies. -/
theorem GeometricModel.evalInGeom_eq (M : RibbonGraphCategoryData C)
    {w : RibbonWord s t} {G : ColoredRibbonSurface C s t} (h : GeometricModel w G) :
    letI := M.category
    letI := M.monoidal
    evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append w =
      cast (M.same s t).symm G.isotopyClass := by
  let := M.category
  let := M.monoidal
  induction h with
  | vertical s => exact (M.vertical s).symm
  | generator => rfl
  | comp _ _ hs ih₁ ih₂ =>
    exact (congrArg₂ (fun f g ↦ f ≫ g) ih₁ ih₂).trans (((M.stack _ _).2 _ hs).symm)
  | tensor _ _ hj ih₁ ih₂ =>
    apply eq_of_heq
    refine (evalInGeom_tensor_heq _ _ _ _ _).trans ?_
    rw [ih₁, ih₂]
    exact ((M.juxtaposition _ _).2 _ hj).symm
  | isotopy _ hi ih => rw [ih, hi.isotopyClass_eq]

/-- All ways of stacking and juxtaposing the same generators give ambient-isotopic surfaces. -/
theorem GeometricModel.ambientIsotopic (h : HasRibbonGraphCategory C) {w : RibbonWord s t}
    {G H : ColoredRibbonSurface C s t} (hG : GeometricModel w G) (hH : GeometricModel w H) :
    AmbientIsotopic G H := by
  obtain ⟨M⟩ := h
  apply (G.isotopyClass_eq_iff H).mp
  have eq := congrArg (cast (M.same s t)) ((hG.evalInGeom_eq M).symm.trans (hH.evalInGeom_eq M))
  simpa only [cast_cast, cast_eq] using eq

end RibbonWord

end Turaev94
