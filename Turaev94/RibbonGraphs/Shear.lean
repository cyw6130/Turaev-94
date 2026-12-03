/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FunProp

/-!
# Horizontal shears of oriented ribbon pieces

The height-dependent translation transports oriented, embedded rectangles and
annuli. Its differential has determinant one, so it carries a positive
transverse field into a positive transverse field on the new support.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

noncomputable section

/-- Differential of a horizontal shear at a height where the shift has derivative `d`. -/
def shearLinear (d : ℝ) : Space →L[ℝ] Space :=
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + d • z).prod yz

theorem shearLinear_apply (d : ℝ) (p : Space) : shearLinear d p = (p.1 + d*p.2.2, p.2) := rfl

theorem lateralShift_fderiv {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (p : Space) :
    fderiv ℝ (lateralShift a) p = shearLinear (deriv a p.2.2) := by
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz
  have h := (ha.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt p z.hasFDerivAt
  exact (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.add h).prodMk yz.hasFDerivAt).fderiv

theorem shearLinear_injective (d : ℝ) : Function.Injective (shearLinear d) := by
  intro p q h
  have hs := congrArg Prod.snd h
  change p.2 = q.2 at hs
  have h₁ := congrArg Prod.fst h
  change p.1 + d*p.2.2 = q.1 + d*q.2.2 at h₁
  rw [hs] at h₁
  exact Prod.ext (add_right_cancel h₁) hs

theorem shearLinear_volume (d : ℝ) (u v w : Space) :
    orientedVolume (shearLinear d u) (shearLinear d v) (shearLinear d w) = orientedVolume u v w := by
  simp only [shearLinear_apply,orientedVolume]
  ring

namespace SmoothPatch

/-- Shear an embedded sheet without changing its parameter domain. -/
def shear (P : SmoothPatch) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : SmoothPatch where
  param := lateralShift a ∘ P.param
  smooth := (contDiff_lateralShift ha).comp P.smooth
  immersion p hp := by
    rw [fderiv_comp p ((contDiff_lateralShift ha).differentiable (by simp) _) (P.smooth.differentiable (by simp) _),
      lateralShift_fderiv ha]
    exact (shearLinear_injective _).comp (P.immersion p hp)

@[simp] theorem shear_support (P : SmoothPatch) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    (P.shear ha).support = lateralShift a '' P.support := (image_image (lateralShift a) P.param unitSquare).symm

@[simp] theorem shear_base (P : SmoothPatch) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (e : Base) :
    (P.shear ha).base e = lateralShift a '' P.base e :=
  (image_image (lateralShift a) (fun x ↦ P.param (x,e.coordinate)) (Icc 0 1)).symm

end SmoothPatch

def Rectangle.shear (B : Rectangle) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : Rectangle where
  toSmoothPatch := B.toSmoothPatch.shear ha
  embedding := (lateralShift_leftInverse a).injective.comp_injOn B.embedding

def Band.shear (B : Band) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : Band :=
  ⟨B.toRectangle.shear ha,B.start⟩

def Coupon.shear (B : Coupon) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : Coupon :=
  ⟨B.toRectangle.shear ha⟩

def Annulus.shear (A : Annulus) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : Annulus where
  toSmoothPatch := A.toSmoothPatch.shear ha
  periodic t ht s := congrArg (lateralShift a) (A.periodic t ht s)
  embedding := (lateralShift_leftInverse a).injective.comp_injOn A.embedding
  increasing := A.increasing

/-- Transport a chosen oriented transverse field to the sheared support. -/
def shearField (a : ℝ → ℝ) (v : Space → Space) (p : Space) : Space :=
  shearLinear (deriv a p.2.2) (v (lateralShift (-a) p))

theorem shearField_continuousOn {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {S : Set Space}
    {v : Space → Space} (hv : ContinuousOn v S) : ContinuousOn (shearField a v) (lateralShift a '' S) := by
  have hc := (contDiff_lateralShift ha.neg).continuous
  have hw : ContinuousOn (v ∘ lateralShift (-a)) (lateralShift a '' S) :=
    hv.comp hc.continuousOn (by rintro _ ⟨p,hp,rfl⟩; simpa only [lateralShift_leftInverse a p] using hp)
  have hd : Continuous fun p : Space ↦ deriv a p.2.2 := (ha.continuous_deriv (by simp)).comp
    (continuous_snd.comp continuous_snd)
  exact (hw.fst.add (hd.continuousOn.mul hw.snd.snd)).prodMk hw.snd

theorem SmoothPatch.positivelyOriented_shear (P : SmoothPatch) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {v : Space → Space} (hv : P.positivelyOriented v) :
    (P.shear ha).positivelyOriented (shearField a v) := by
  intro p hp
  change 0 < orientedVolume (fderiv ℝ (lateralShift a ∘ P.param) p (1,0))
    (fderiv ℝ (lateralShift a ∘ P.param) p (0,1)) (shearField a v (lateralShift a (P.param p)))
  rw [fderiv_comp p ((contDiff_lateralShift ha).differentiable (by simp) _) (P.smooth.differentiable (by simp) _),
    lateralShift_fderiv ha]
  simp only [ContinuousLinearMap.comp_apply,shearField,lateralShift_leftInverse a (P.param p)]
  exact (shearLinear_volume _ _ _ _).symm ▸ hv p hp

end

end Turaev94.RibbonGraphs
