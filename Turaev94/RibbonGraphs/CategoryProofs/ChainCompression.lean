/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition

/-!
# Affine compression of ribbon pieces

Each half of a stack uses the same linear map on tangent vectors. Its determinant
is one half, so it transports the positive transverse half-space of every patch.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

noncomputable section

/-- The linear part of the affine map into a half-height slab. -/
def compressLinear : Space →L[ℝ] Space :=
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz).prod
      ((2 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz))

theorem compressLinear_apply (p : Space) :
    compressLinear p = (p.1, p.2.1, p.2.2 / 2) := by
  simp [compressLinear, div_eq_inv_mul]

theorem compressLinear_injective : Function.Injective compressLinear := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩
  simp [compressLinear_apply]

theorem compressHeight_injective (a : ℝ) : Function.Injective (compressHeight a) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩
  simp [compressHeight]

theorem hasFDerivAt_compressHeight (a : ℝ) (p : Space) :
    HasFDerivAt (compressHeight a) compressLinear p := by
  have he : compressHeight a = fun x ↦ (0,0,a) + compressLinear x := by
    funext x
    simp [compressHeight, compressLinear_apply]
  rw [he]
  exact compressLinear.hasFDerivAt.const_add _

theorem contDiff_compressHeight (a : ℝ) : ContDiff ℝ ∞ (compressHeight a) := by
  unfold compressHeight
  fun_prop

theorem orientedVolume_compressLinear (u v w : Space) :
    orientedVolume (compressLinear u) (compressLinear v) (compressLinear w) =
      orientedVolume u v w / 2 := by
  simp only [compressLinear_apply, orientedVolume]
  ring

/-- Put a smooth patch in the half-slab starting at height `a`. -/
def SmoothPatch.compress (P : SmoothPatch) (a : ℝ) : SmoothPatch where
  param := compressHeight a ∘ P.param
  smooth := (contDiff_compressHeight a).comp P.smooth
  immersion p hp := by
    rw [fderiv_comp p (hasFDerivAt_compressHeight a _).differentiableAt
      (P.smooth.differentiable (by decide) p), (hasFDerivAt_compressHeight a _).fderiv]
    exact compressLinear_injective.comp (P.immersion p hp)

@[simp] theorem SmoothPatch.compress_support (P : SmoothPatch) (a : ℝ) :
    (P.compress a).support = compressHeight a '' P.support :=
  (image_image (compressHeight a) P.param unitSquare).symm

@[simp] theorem SmoothPatch.compress_base (P : SmoothPatch) (a : ℝ) (e : Base) :
    (P.compress a).base e = compressHeight a '' P.base e :=
  (image_image (compressHeight a) (fun x ↦ P.param (x,e.coordinate)) (Icc 0 1)).symm

theorem SmoothPatch.compress_orientedSupport (P : SmoothPatch) (a : ℝ) :
    (P.compress a).orientedSupport = compressTangent a '' P.orientedSupport := by
  have hd (p u : ℝ × ℝ) : fderiv ℝ (P.compress a).param p u =
      compressLinear (fderiv ℝ P.param p u) := by
    change fderiv ℝ (compressHeight a ∘ P.param) p u = _
    rw [fderiv_comp p (hasFDerivAt_compressHeight a _).differentiableAt
      (P.smooth.differentiable (by decide) p), (hasFDerivAt_compressHeight a _).fderiv]
    rfl
  ext ⟨x,w⟩
  constructor
  · rintro ⟨p,hp,rfl,h⟩
    let v : Space := (w.1,w.2.1,2*w.2.2)
    have hv : compressLinear v = w := by simp [v, compressLinear_apply]
    refine ⟨(P.param p,v), ⟨p,hp,rfl,?_⟩, Prod.ext rfl ((compressLinear_apply v).symm.trans hv)⟩
    rw [hd, hd, ← hv, orientedVolume_compressLinear] at h
    linarith
  · rintro ⟨⟨_,v⟩, ⟨p,hp,rfl,h⟩, he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine ⟨p,hp,rfl,?_⟩
    rw [hd, hd]
    change 0 < orientedVolume _ _ (v.1,v.2.1,v.2.2/2)
    rw [← compressLinear_apply, orientedVolume_compressLinear]
    linarith

/-- Affine compression of an embedded rectangle. -/
def Rectangle.compress (P : Rectangle) (a : ℝ) : Rectangle where
  toSmoothPatch := P.toSmoothPatch.compress a
  embedding := (compressHeight_injective a).comp_injOn P.embedding

/-- The original direction of a band in its half of the stack. -/
def Band.compress (B : Band) (a : ℝ) : Band := ⟨B.toRectangle.compress a, B.start⟩

theorem Band.compress_directedSide (B : Band) (a : ℝ) :
    (B.compress a).directedSide = compressHeight a '' B.directedSide :=
  (image_image (compressHeight a) (fun t ↦ B.param (if B.start = .bottom then 1 else 0,t))
    (Icc 0 1)).symm

/-- The original coupon parametrized in its half of the stack. -/
def Coupon.compress (Q : Coupon) (a : ℝ) : Coupon := ⟨Q.toRectangle.compress a⟩

/-- An old annulus retains its angular parametrization in the stack. -/
def Annulus.compress (A : Annulus) (a : ℝ) : Annulus where
  toSmoothPatch := A.toSmoothPatch.compress a
  periodic t ht s := congrArg (compressHeight a) (A.periodic t ht s)
  embedding := (compressHeight_injective a).comp_injOn A.embedding
  increasing := A.increasing

theorem Annulus.compress_directedBoundary (A : Annulus) (a : ℝ) :
    (A.compress a).directedBoundary = compressHeight a '' A.directedBoundary :=
  A.toSmoothPatch.compress_base a _

end

end Turaev94.RibbonGraphs
