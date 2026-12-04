/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.Moves
public import Turaev94.KirbyCalculus.InvarianceProofs.TraceClosure
public import Turaev94.ModularCategories.Basic
import Turaev94.ModularCategories.MultiplicityProofs.Schur

/-!
# A single unit-framed circle as a closed ribbon word

Closing a strand with one signed twist takes its ribbon trace. For a simple
color this contributes one power of the twist scalar times its dimension.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.KirbySign

open CategoryTheory MonoidalCategory TauCeti RibbonWord SignedColor

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- A cup, one signed twist on its downward branch, and the opposite cap. -/
def circleWord (s : KirbySign) (X : C) : RibbonWord ([] : List (SignedColor C)) [] :=
  let sign := match s with | positive => CrossingSign.pos | negative => CrossingSign.neg
  (twist sign X).traceClosure

variable [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]

/-- Evaluation of the closed twisted strand is the trace of the signed twist. -/
theorem evalWord_circleWord (s : KirbySign) (X : C) :
    evalWord (s.circleWord X) = ribbonTrace (match s with
      | positive => BalancedCategory.twist.hom.app X
      | negative => BalancedCategory.twist.inv.app X) := by
  cases s <;> exact evalWord_traceClosure _ rfl

variable {K I : Type*} [CommRing K] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C]

/-- Schur coordinates of the unit-framed circle of either sign. -/
theorem evalWord_circleWord_obj (s : KirbySign) (F : TuraevColors K C I) (i : I) :
    End.of (evalWord (s.circleWord (F.obj i))) =
      algebraMap K (End (𝟙_ C)) (((F.twistUnit i ^ s.framing : Kˣ) : K) * F.colorDim i) := by
  rw [evalWord_circleWord, TuraevColors.colorDim, ← F.scalarTrace_smul, F.algebraMap_scalarTrace]
  apply congrArg (fun f : F.obj i ⟶ F.obj i ↦ End.of (ribbonTrace f))
  have ht := congrArg End.asHom (F.algebraMap_twistUnit i)
  change (F.twistUnit i).val • 𝟙 (F.obj i) = BalancedCategory.twist.hom.app (F.obj i) at ht
  cases s with
  | positive => simpa only [framing, zpow_one] using ht.symm
  | negative =>
    simp only [framing, zpow_neg_one]
    symm
    change (F.twistUnit i).inv • 𝟙 (F.obj i) = BalancedCategory.twist.inv.app (F.obj i)
    apply (cancel_mono (BalancedCategory.twist.hom.app (F.obj i))).mp
    rw [Iso.inv_hom_id_app, ← ht, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul, Units.inv_val, one_smul]
    rfl

end Turaev94.KirbyCalculus.KirbySign
