/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainAssembly

/-!
# Geometric incidences at surviving ports

An assembled base is exactly the compressed old base selected by the port.
Outer intervals therefore retain their prescribed positions, and coupon slots
retain their original parameters on the compressed coupon.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StackAssembly

open Set CategoryTheory MonoidalCategory LateralPlacement StackPorts
noncomputable section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

def oldBase : StackBand G.surface H.surface × Base → Set Space
  | (.inl b,e) => compressHeight 0 '' (G.surface.band b).base e
  | (.inr b,e) => compressHeight (1/2) '' (H.surface.band b).base e

theorem directedBase_eq (b : StackBand G.surface H.surface) (e : Base) :
    b.directedBase G H e = oldBase G H (b,b.originalBase G H e) := by
  cases b <;> cases e <;> rfl

theorem source_component (p : Target G.surface H.surface) :
    joinedComponent G.surface H.surface (oldEnd G.surface H.surface p).1 = ((componentEnds G H).symm p).1.val := by
  rw [← source_of_port G H p]
  exact (JoinedBand.endPiece G H _ _).property

theorem base_at_port (p : Target G.surface H.surface) :
    let end' := (ends G H).symm p
    ((pieces G H).band end'.1).base end'.2 = oldBase G H (oldEnd G.surface H.surface p) := by
  dsimp only
  rw [ends_symm_apply,band_apply,(bandOf_spec ..).bases,directedBase_eq,source_of_port]

private theorem image_interval (a z : ℝ) {n : ℕ} (i : Fin n) :
    compressHeight a '' standardInterval i z = standardInterval i (a+z/2) := by
  ext ⟨x,y,w⟩
  rw [mem_compressHeight_image]
  simp only [standardInterval,mem_ofPred_eq,and_congr_right_iff]
  intro _ _
  constructor <;> intro h <;> linarith

theorem base_at_original (p : Target G.surface H.surface) :
    oldBase G H (oldEnd G.surface H.surface p) = portBase (pieces G H)
      (combinedArity G.surface H.surface) (combinedInterval G.surface H.surface) p := by
  have lower (p : Port _ _ _ G.surface.arity) :
      oldBase G H ((originalEnds G.surface H.surface).symm (.inl p)) =
      compressHeight 0 '' portBase G.surface.toRibbonPieces G.surface.arity G.surface.interval p := by
    change compressHeight 0 '' (G.surface.band (G.surface.ends.symm p).1).base (G.surface.ends.symm p).2 = _
    rw [G.surface.base_eq,Prod.mk.eta,Equiv.apply_symm_apply]
    cases p <;> rfl
  have upper (p : Port _ _ _ H.surface.arity) :
      oldBase G H ((originalEnds G.surface H.surface).symm (.inr p)) =
      compressHeight (1/2) '' portBase H.surface.toRibbonPieces H.surface.arity H.surface.interval p := by
    change compressHeight (1/2) '' (H.surface.band (H.surface.ends.symm p).1).base (H.surface.ends.symm p).2 = _
    rw [H.surface.base_eq,Prod.mk.eta,Equiv.apply_symm_apply]
    cases p <;> rfl
  unfold oldEnd
  cases p with
  | input i => simpa [original,portBase,lower] using image_interval 0 0 i
  | output i =>
    change oldBase G H ((originalEnds G.surface H.surface).symm (.inr (.output i))) = standardInterval i 1
    rw [upper]; change compressHeight (1/2) '' standardInterval i 1 = _
    rw [image_interval]; norm_num
  | coupon q e i =>
    induction q using Fin.addCases with
    | left q =>
      simp only [original,Fin.addCases_left,lower,portBase,lower_coupon_apply,combinedInterval]
      exact image_image ..
    | right q =>
      simp only [original,Fin.addCases_right,upper,portBase,upper_coupon_apply,combinedInterval]
      exact image_image ..

theorem band_base (b : Fin (pieces G H).bands) (a : Base) :
    ((pieces G H).band b).base a = portBase (pieces G H) (combinedArity G.surface H.surface)
      (combinedInterval G.surface H.surface) (ends G H (b,a)) := by
  simpa only [Equiv.symm_apply_apply] using
    (base_at_port G H (ends G H (b,a))).trans (base_at_original G H _)

end

end Turaev94.RibbonGraphs.StackAssembly
