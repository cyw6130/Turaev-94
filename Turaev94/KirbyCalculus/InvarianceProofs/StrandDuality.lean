/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ChangeOfCut
public import Turaev94.KirbyCalculus.SlicedDiagram

/-!
# Transport of elementary readings under reversal of marked strands

A reversed color comes with its identification with the old right dual. At a
crossing the resulting square is naturality of the signed braiding. At an
extremum the two pivotal pairings exchange roles.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory TauCeti SignedColor RibbonWord WordEvalProofs

variable {C M : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C]

omit [BraidedCategory C] [BalancedCategory C] in
/-- Comparison with the tensor product without its trailing unit. -/
theorem cutIso_pair_hom {f g : M → SignedColor C} (e : ∀ i, (f i).object ≅ (g i).object) (a b : M) :
    (cutIso e [a,b]).hom ≫ (boundaryPairIso (g a) (g b)).hom =
    (boundaryPairIso (f a) (f b)).hom ≫ ((e a).hom ⊗ₘ (e b).hom) := by
  change ((e a).hom ⊗ₘ ((e b).hom ⊗ₘ 𝟙 _)) ≫ (g a).object ◁ (ρ_ _).hom =
    (f a).object ◁ (ρ_ _).hom ≫ ((e a).hom ⊗ₘ (e b).hom)
  rw [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, tensorHom_id,
    rightUnitor_naturality]

/-- A crossing commutes with arbitrary isomorphisms on its two signed objects. -/
theorem eval_crossing_cutIso {f g : M → SignedColor C} (e : ∀ i, (f i).object ≅ (g i).object)
    (sign : CrossingSign) (a b : M) :
    evalWord (crossing sign (f a) (f b)) ≫ (cutIso e [b,a]).hom =
      (cutIso e [a,b]).hom ≫ evalWord (crossing sign (g a) (g b)) := by
  rw [← cancel_mono (boundaryPairIso (g b) (g a)).hom]
  simp only [eval_crossing, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [cutIso_pair_hom, Iso.inv_hom_id_assoc, ← Category.assoc (cutIso e [a,b]).hom,
    cutIso_pair_hom, Category.assoc]
  exact congrArg (_ ≫ ·) (@BraidedCategory.braiding_naturality C _ _ (signedBraiding sign)
    _ _ _ _ (e a).hom (e b).hom).symm

/-- An unchanged strand, or a reversed strand labeled by an object isomorphic to its right dual. -/
inductive StrandDuality (X : C)
  | keep
  | reverse (Y : C) (e : Y ≅ Xᘁ)

namespace StrandDuality

variable {X : C}

/-- Object assigned to the strand in its new direction. -/
def color : StrandDuality X → C
  | .keep => X
  | .reverse Y _ => Y

/-- Which choices reverse the orientation of the core. -/
def reversed : StrandDuality X → Bool
  | .keep => false
  | .reverse .. => true

/-- Read an originally downward strand in its new direction. -/
def downColor : StrandDuality X → SignedColor C
  | .keep => .down X
  | .reverse Y _ => .up Y

/-- Read an originally upward strand in its new direction. -/
def upColor : StrandDuality X → SignedColor C
  | .keep => .up X
  | .reverse Y _ => .down Y

/-- Object isomorphism at an originally downward cut. -/
noncomputable def downIso : (z : StrandDuality X) → X ≅ z.downColor.object
  | .keep => Iso.refl _
  | .reverse _ e => reverseDownIso e

/-- Object isomorphism at an originally upward cut. -/
def upIso : (z : StrandDuality X) → Xᘁ ≅ z.upColor.object
  | .keep => Iso.refl _
  | .reverse _ e => e.symm

variable {origin : M → C} (z : ∀ i, StrandDuality (origin i))

/-- Interpret a signed mark after changing its direction and color. -/
def read : SignedColor M → SignedColor C
  | .down i => (z i).downColor
  | .up i => (z i).upColor

end StrandDuality
end Turaev94.KirbyCalculus
