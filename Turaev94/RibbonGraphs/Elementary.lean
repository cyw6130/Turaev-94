/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Coloring
public import Turaev94.RibbonGraphs.Crossing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Colored elementary ribbon tangles in the slab

The product rectangles give the vertical tangle for any signed boundary. Two displaced strips
give either overcrossing for every choice of directions of the cores (Turaev I.2.3).
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Color carried along a band whose signed color is prescribed at a horizontal cut. -/
def strandColor : SignedColor C → C
  | .down V | .up V => V

/-- Initial end of a band in a chart which goes from bottom to top. -/
def strandStart : SignedColor C → Base
  | .down _ => .top
  | .up _ => .bottom

/-- The colored vertical tangle on a list of directed objects. -/
def verticalTangle (s : List (SignedColor C)) : ColoredRibbonTangle C s s :=
  ⟨{ surface := verticalSurface fun i : Fin s.length ↦ strandStart s[i]
     bandColor := fun i ↦ strandColor s[i]
     annulusColor := Fin.elim0
     input_colors := fun i ↦ by
       change (if !decide (strandStart s[i] = .bottom) then SignedColor.down (strandColor s[i])
           else .up (strandColor s[i])) = s[i]
       cases s[i] <;> rfl
     output_colors := fun i ↦ by
       change (if decide (strandStart s[i] = .top) then SignedColor.down (strandColor s[i])
           else .up (strandColor s[i])) = s[i]
       cases s[i] <;> rfl
     couponColor := fun q ↦ q.elim0 }, rfl⟩

/-- The crossing with positive depth carrying the initially left strand over, and negative
depth carrying it under. Directions of both cores are determined by the two signed colors. -/
def crossingTangle (d : ℝ) (hd : d ≠ 0) (a b : SignedColor C) :
    ColoredRibbonTangle C [a,b] [b,a] :=
  ⟨{ surface := crossingSurface d hd (fun i ↦ strandStart (if i = 0 then a else b))
     bandColor := fun (i : Fin 2) ↦ strandColor (if i = 0 then a else b)
     annulusColor := Fin.elim0
     input_colors := fun i ↦ by
       change Fin 2 at i
       fin_cases i <;> cases a <;> cases b <;> rfl
     output_colors := fun i ↦ by
       change Fin 2 at i
       fin_cases i <;> cases a <;> cases b <;> rfl
     couponColor := fun q ↦ q.elim0 }, rfl⟩

/-- A crossing occupies points away from the picture plane even though both its boundary
collars lie in that plane. -/
theorem crossingSurface_exists_depth_ne_zero (d : ℝ) (hd : d ≠ 0) (dir : Fin 2 → Base) :
    ∃ p ∈ (crossingSurface d hd dir).support, p.2.1 ≠ 0 := by
  let p := (crossingBand d dir 1).param (1/2,1/2)
  have hs : (1/2,1/2) ∈ unitSquare := by norm_num [unitSquare]
  refine ⟨p, (mem_crossingPieces d dir p).2 ⟨1, (Set.mem_image_of_mem _ hs)⟩, ?_⟩
  have ht₁ : 0 < crossingTime (1/2) := Real.smoothTransition.pos_of_pos (by norm_num)
  have ht₂ : crossingTime (1/2) < 1 := Real.smoothTransition.lt_one_of_lt_one (by norm_num)
  change (shiftedParam 1 (crossingHorizontal 1) (crossingDepth d 1) (1/2,1/2)).2.1 ≠ 0
  rw [shiftedParam_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  change crossingDepth d 1 (1/2) ≠ 0
  rw [crossingDepth, ite_eq_right h10]
  exact mul_ne_zero (mul_ne_zero hd ht₁.ne') (sub_pos.mpr ht₂).ne'

end

end Turaev94.RibbonGraphs
