/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.CollarReparametrization
public import Turaev94.RibbonGraphs.CategoryLaws.LayerHeight
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Affine layer coordinates for nested vertical stacks

The change to the other bracketing induces a smooth increasing change of
height in the original graph's own slab. Point and tangent transports
commute with the source and destination affine embeddings.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

/-- An orientation-preserving affine embedding in the height coordinate. -/
structure AffineLayer where
  offset : ℝ
  scale : ℝ
  positive : 0 < scale

namespace AffineLayer

variable (A B : AffineLayer)

def height (z : ℝ) : ℝ := A.offset + A.scale*z

def point (p : Space) : Space := (p.1,p.2.1,A.height p.2.2)

def tangent (x : Space × Space) : Space × Space := (A.point x.1,(x.2.1,x.2.2.1,A.scale*x.2.2.2))

theorem smooth_point : ContDiff ℝ ∞ A.point := by unfold point height; fun_prop

theorem derivative (p v : Space) : fderiv ℝ A.point p v = (A.tangent (p,v)).2 := by
  let x := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz
  let D := x.prod (y.prod (A.scale • z))
  have eq : A.point = fun v ↦ (0,0,A.offset) + D v := by
    funext v
    apply Prod.ext
    · exact (zero_add _).symm
    · exact Prod.ext (zero_add _).symm rfl
  rw [eq,(D.hasFDerivAt.const_add _).fderiv]
  rfl

/-- The half-slab used in the definition of a vertical stack. -/
noncomputable def half (a : ℝ) : AffineLayer := ⟨a,1/2,by norm_num⟩

theorem half_point (a : ℝ) : (half a).point = compressHeight a := by
  funext p
  exact Prod.ext rfl (Prod.ext rfl (by change a + (1/2)*p.2.2 = a+p.2.2/2; ring))

theorem half_tangent (a : ℝ) : (half a).tangent = compressTangent a := by
  funext p
  exact Prod.ext (congrFun (half_point a) _) (Prod.ext rfl (Prod.ext rfl (by change (1/2)*p.2.2.2 = p.2.2.2/2; ring)))

/-- Embed in the inner layer and then in the outer one. -/
def trans (A B : AffineLayer) : AffineLayer :=
  ⟨B.height A.offset,B.scale*A.scale,mul_pos B.positive A.positive⟩

theorem trans_point : (A.trans B).point = B.point ∘ A.point := by
  funext p
  exact Prod.ext rfl (Prod.ext rfl (by dsimp [point,height,trans]; ring))

theorem trans_tangent : (A.trans B).tangent = B.tangent ∘ A.tangent := by
  funext x
  exact Prod.ext (congrFun (A.trans_point B) x.1) (Prod.ext rfl (Prod.ext rfl (mul_assoc ..)))

/-- The conjugated motion in the coordinates of one graph layer. -/
theorem exists_reparametrization (I : AmbientIsotopy) (f : ℝ → ℝ)
    (endpoint : ∀ p : Space, I.endpoint p = (p.1,p.2.1,f p.2.2)) (smooth : ContDiff ℝ ∞ f)
    (positive : ∀ z, 0 < deriv f z) (onto : Surjective f)
    (lower : f (A.height 0) = B.height 0) (upper : f (A.height 1) = B.height 1)
    (d : ℝ) (far : ∀ z ∈ Icc (0:ℝ) 1, z < 1-d → f (A.height z) = B.height z) :
    ∃ J : AmbientIsotopy, J.ChangesTopCollar d ∧ I.endpoint ∘ A.point = B.point ∘ J.endpoint ∧
      I.tangentEndpoint ∘ A.tangent = B.tangent ∘ J.tangentEndpoint := by
  let h (z : ℝ) := (f (A.height z)-B.offset)/B.scale
  have sh : ContDiff ℝ ∞ h := by dsimp [h,height]; fun_prop
  have ph (z) : 0 < deriv h z := by
    have az : HasDerivAt A.height A.scale z := by
      change HasDerivAt (fun z : ℝ ↦ A.offset + A.scale*z) A.scale z
      convert (((hasDerivAt_id z).const_mul A.scale).const_add A.offset) using 1 <;> simp
    have eq := (((smooth.differentiable (by decide) _).hasDerivAt.comp z az).sub_const B.offset).div_const B.scale
    rw [show deriv h z = _ from eq.deriv]
    exact div_pos (mul_pos (positive _) A.positive) B.positive
  have surj : Surjective h := by
    intro y
    obtain ⟨w,hw⟩ := onto (B.height y)
    refine ⟨(w-A.offset)/A.scale,?_⟩
    have ay : A.height ((w-A.offset)/A.scale) = w := by
      dsimp [height]; field_simp [A.positive.ne']; ring
    dsimp only [h]
    rw [ay,hw]
    dsimp only [height]
    field_simp [B.positive.ne']
    ring
  have normal {z : ℝ} (h₀ : f (A.height z) = B.height z) : h z = z := by
    dsimp only [h]; rw [h₀]; dsimp only [height]; field_simp [B.positive.ne']; ring
  obtain ⟨J,hJ⟩ := exists_height_isotopy_endpoint h sh ph surj (normal lower) (normal upper)
  have points : I.endpoint ∘ A.point = B.point ∘ J.endpoint := by
    funext p
    simp only [Function.comp_apply,endpoint,hJ,point,Prod.mk.injEq,true_and,height,h]
    field_simp [B.positive.ne']
    ring
  refine ⟨J,⟨fun p _ ↦ by rw [hJ]; exact ⟨rfl,rfl⟩,fun p hp hz ↦ by
    rw [hJ,normal (far _ hp hz)]⟩,points,?_⟩
  funext x
  have eq := congrArg (fun g : Space → Space ↦ fderiv ℝ g x.1) points
  rw [fderiv_comp _ (I.differentiable_endpoint _) (A.smooth_point.differentiable (by decide) _),
    fderiv_comp _ (B.smooth_point.differentiable (by decide) _) (J.differentiable_endpoint _)] at eq
  have deriv := DFunLike.congr_fun eq x.2
  simp only [ContinuousLinearMap.comp_apply,derivative] at deriv
  exact Prod.ext (congrFun points x.1) deriv

end AffineLayer
end Turaev94.RibbonGraphs

