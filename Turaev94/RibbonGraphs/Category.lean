/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Projection

/-!
# Objects and geometric homs of Turaev's two ribbon graph categories

Both object types consist of signed boundary words. Their quivers have
smooth ambient-isotopy classes as arrows. A sliced representative realizes
a word when reading its actual local features yields that word up to I.3.4.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection

/-- The objects of the colored ribbon graph category in I.2.3. -/
def RibbonGraphCat (C : Type*) := List (SignedColor C)

/-- The same boundaries as objects of the colored ribbon tangle subcategory. -/
def RibbonTangleCat (C : Type*) := List (SignedColor C)

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

instance : Quiver.{max u v} (RibbonGraphCat C) where
  Hom := RibbonGraphs.RibbonGraphHom C

instance : Quiver.{max u v} (RibbonTangleCat C) where
  Hom := RibbonGraphs.RibbonTangleHom C

/-- A word represents a given geometric isotopy class via a standard-position drawing. -/
def RibbonWord.Realizes {s t : List (SignedColor C)} (w : RibbonWord s t) (g : RibbonGraphHom C s t) :
    Prop :=
  ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H) (d : SlicedProjection D),
    d.realization = g ∧ WordEquiv true d.readWord w

/-- The generators whose images are specified in clauses (2) and (3) of Theorem I.2.5. -/
def RibbonGenerator.IsDefining {s t : List (SignedColor C)} : RibbonGenerator s t → Prop
  | .x .pos _ _ | .twist .pos _ | .cup _ | .cap _ | .coupon _ => True
  | _ => False

end Turaev94
