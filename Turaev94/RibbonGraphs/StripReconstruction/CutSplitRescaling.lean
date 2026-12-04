/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainCompression
public import Turaev94.RibbonGraphs.Stacking
public import Turaev94.RibbonGraphs.Projection

/-!
# Rescaling cut pieces back to unit height

Expansion is the inverse of the affine compression used by a stacked
representative. It keeps the full material parametrization, including a
band's marked base and an annulus's angular direction.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

noncomputable section

theorem compressHeight_expandHeight (a : ℝ) (p : Space) : compressHeight a (expandHeight a p) = p := by
  obtain ⟨x,y,z⟩ := p
  rw [expandHeight_apply]
  exact Prod.ext rfl (Prod.ext rfl (by change a+(2*z-2*a)/2 = z; ring))

theorem expandHeight_compressHeight (a : ℝ) (p : Space) : expandHeight a (compressHeight a p) = p := by
  obtain ⟨x,y,z⟩ := p
  change expandHeight a (x,y,a+z/2) = _
  rw [expandHeight_apply]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

/-- The original material square of a half-height patch with heights expanded. -/
def SmoothPatch.expand (P : SmoothPatch) (a : ℝ) : SmoothPatch where
  param := expandHeight a ∘ P.param
  smooth := (contDiff_const.add expandLinear.contDiff).comp P.smooth
  immersion p hp := by
    have left : compressHeight a ∘ (expandHeight a ∘ P.param) = P.param :=
      funext (fun q ↦ compressHeight_expandHeight a (P.param q))
    have d := congrArg (fun f : ℝ × ℝ → Space ↦ fderiv ℝ f p) left
    have sm : ContDiff ℝ ∞ (expandHeight a ∘ P.param) :=
      (contDiff_const.add expandLinear.contDiff).comp P.smooth
    rw [fderiv_comp p (hasFDerivAt_compressHeight a _).differentiableAt (sm.differentiable (by decide) _)] at d
    intro x y eq
    apply P.immersion p hp
    rw [← d]
    exact congrArg (fderiv ℝ (compressHeight a) ((expandHeight a ∘ P.param) p)) eq

theorem SmoothPatch.compress_expand (P : SmoothPatch) (a : ℝ) : (P.expand a).compress a = P := by
  cases P with
  | mk f sm imm =>
    unfold SmoothPatch.expand SmoothPatch.compress
    congr 1
    exact funext (fun p ↦ compressHeight_expandHeight a (f p))

theorem SmoothPatch.expand_support (P : SmoothPatch) (a : ℝ) :
    (P.expand a).support = expandHeight a '' P.support := (image_image (expandHeight a) P.param unitSquare).symm

theorem SmoothPatch.expand_base (P : SmoothPatch) (a : ℝ) (b : Base) :
    (P.expand a).base b = expandHeight a '' P.base b :=
  (image_image (expandHeight a) (fun u ↦ P.param (u,b.coordinate)) (Icc 0 1)).symm

theorem SmoothPatch.compress_expand_orientedSupport (P : SmoothPatch) (a : ℝ) :
    compressTangent a '' (P.expand a).orientedSupport = P.orientedSupport :=
  ((P.expand a).compress_orientedSupport a).symm.trans (congrArg SmoothPatch.orientedSupport (P.compress_expand a))

theorem SmoothPatch.IsBlackboard.expand {P : SmoothPatch} (black : P.IsBlackboard) (a : ℝ) :
    (P.expand a).IsBlackboard := by
  intro p hp
  have deriv := (expandLinear.hasFDerivAt (x := P.param p)).const_add (0,0,-2*a)
  have d := (deriv.comp p (P.smooth.differentiable (by decide) p).hasFDerivAt).fderiv
  change 0 < pictureArea (picture (fderiv ℝ (expandHeight a ∘ P.param) p _))
    (picture (fderiv ℝ (expandHeight a ∘ P.param) p _))
  rw [show fderiv ℝ (expandHeight a ∘ P.param) p = expandLinear.comp (fderiv ℝ P.param p) from d]
  have pos := black p hp
  let x := fderiv ℝ P.param p (1,0)
  let y := fderiv ℝ P.param p (0,1)
  change (0:ℝ) < x.1 * ((2:ℕ) • y.2.2) - ((2:ℕ) • x.2.2) * y.1
  change 0 < x.1*y.2.2-x.2.2*y.1 at pos
  simp only [two_nsmul]
  linarith only [pos]

/-- Expand an embedded material rectangle without changing its coordinates. -/
def Rectangle.expand (P : Rectangle) (a : ℝ) : Rectangle where
  toSmoothPatch := P.toSmoothPatch.expand a
  embedding := (LeftInverse.injective (compressHeight_expandHeight a)).comp_injOn P.embedding

/-- Expand a cut band, retaining its marked longitudinal direction. -/
def Band.expand (B : Band) (a : ℝ) : Band := ⟨B.toRectangle.expand a,B.start⟩

/-- Expand an uncut annulus in one half. -/
def Annulus.expand (A : Annulus) (a : ℝ) : Annulus where
  toSmoothPatch := A.toSmoothPatch.expand a
  embedding := (LeftInverse.injective (compressHeight_expandHeight a)).comp_injOn A.embedding
  periodic u hu t := congrArg (expandHeight a) (A.periodic u hu t)
  increasing := A.increasing

/-- Expand a coupon wholly contained in one half. -/
def Coupon.expand (Q : Coupon) (a : ℝ) : Coupon := ⟨Q.toRectangle.expand a⟩

theorem Band.expand_directedSide (B : Band) (a : ℝ) :
    (B.expand a).directedSide = expandHeight a '' B.directedSide :=
  (image_image (expandHeight a) (fun t ↦ B.param (if B.start = .bottom then 1 else 0,t)) (Icc 0 1)).symm

theorem Annulus.expand_directedBoundary (A : Annulus) (a : ℝ) :
    (A.expand a).directedBoundary = expandHeight a '' A.directedBoundary := A.toSmoothPatch.expand_base a _

end

end Turaev94.RibbonGraphs
