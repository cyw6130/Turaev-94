/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection

/-!
# Joining the horizontal slices of two vertical strips

A cut with the same signed boundary on its two sides permits concatenation of the
actual horizontal slices. Reading the result gives the composite modulo associativity
and the identity law.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.Slices

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t a b c : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
    {D : StandardProjection G}

/-- Join consecutive lists of slices at their common signed cut. -/
noncomputable def append {a b : List (SignedColor C)} (l : Slices D a b) (u : Slices D b c) : Slices D a c :=
  match l with
  | .vertical _ => u
  | .step S rest => .step S (append rest u)

@[simp] theorem events_append (l : Slices D a b) (u : Slices D b c) :
    (l.append u).events = l.events ++ u.events := by
  induction l with
  | vertical => rfl
  | step S rest ih => exact congrArg (S.feature.event :: ·) (ih u)

/-- Concatenation preserves the read word up to the coupon-free category laws. -/
theorem append_readWord (l : Slices D a b) (u : Slices D b c) :
    WordEquiv false (l.append u).readWord (l.readWord.comp u.readWord) := by
  induction l with
  | vertical => exact (WordEquiv.idComp _).symm
  | step S rest ih => exact (WordEquiv.comp (.refl S.word) (ih u)).trans (WordEquiv.assoc ..).symm

end Turaev94.RibbonGraphs.StandardProjection.Slices
