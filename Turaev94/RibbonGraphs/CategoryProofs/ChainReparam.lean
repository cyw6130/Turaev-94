/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition

/-!
# Positive changes of parameters of ribbon charts

The determinant of a change of parameters multiplies the oriented volume of
the two chart tangents and any transverse vector. A positive change that maps
the closed square bijectively to itself therefore preserves its oriented patch.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

/-- The determinant in the ordered width and longitudinal coordinates of a strip. -/
def stripDet (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) : ℝ :=
  (D (1,0)).1*(D (0,1)).2 - (D (1,0)).2*(D (0,1)).1

private theorem strip_linear_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : (ℝ × ℝ) →L[ℝ] E) (p : ℝ × ℝ) :
    D p = p.1 • D (1,0) + p.2 • D (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  simp

theorem injective_of_stripDet_pos {D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} (h : 0 < stripDet D) :
    Injective D := by
  apply (injective_iff_map_eq_zero D).mpr
  rintro ⟨x,y⟩ he
  rw [strip_linear_apply] at he
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  change x*(D (1,0)).1+y*(D (0,1)).1 = 0 at hx
  change x*(D (1,0)).2+y*(D (0,1)).2 = 0 at hy
  have zero (x : ℝ) (hx : x*stripDet D = 0) : x = 0 := (mul_eq_zero.mp hx).resolve_right h.ne'
  exact Prod.ext (zero x (by unfold stripDet; linear_combination (D (0,1)).2*hx - (D (0,1)).1*hy))
    (zero y (by unfold stripDet; linear_combination (D (1,0)).1*hy - (D (1,0)).2*hx))

theorem orientedVolume_comp_strip (L : (ℝ × ℝ) →L[ℝ] Space) (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)
    (w : Space) :
    orientedVolume (L (D (1,0))) (L (D (0,1))) w =
      stripDet D * orientedVolume (L (1,0)) (L (0,1)) w := by
  rw [strip_linear_apply L (D (1,0)),strip_linear_apply L (D (0,1))]
  simp [stripDet,orientedVolume]
  ring

/-- A positively oriented regular change of parameters on the closed unit square. -/
structure SquareReparam where
  toFun : ℝ × ℝ → ℝ × ℝ
  smooth : ContDiff ℝ ∞ toFun
  bijective : BijOn toFun unitSquare unitSquare
  positive : ∀ p ∈ unitSquare, 0 < stripDet (fderiv ℝ toFun p)

/-- Reparametrize an oriented smooth patch. -/
noncomputable def SmoothPatch.reparam (P : SmoothPatch) (φ : SquareReparam) : SmoothPatch where
  param := P.param ∘ φ.toFun
  smooth := P.smooth.comp φ.smooth
  immersion p hp := by
    rw [fderiv_comp p (P.smooth.differentiable (by decide) _) (φ.smooth.differentiable (by decide) p)]
    exact (P.immersion _ (φ.bijective.mapsTo hp)).comp (injective_of_stripDet_pos (φ.positive p hp))

theorem SmoothPatch.reparam_orientedSupport (P : SmoothPatch) (φ : SquareReparam) :
    (P.reparam φ).orientedSupport = P.orientedSupport := by
  have vol (p : ℝ × ℝ) (hp : p ∈ unitSquare) (v : Space) :
      let E := fderiv ℝ (P.reparam φ).param p
      let D := fderiv ℝ P.param (φ.toFun p)
      0 < orientedVolume (E (1,0)) (E (0,1)) v ↔
        0 < orientedVolume (D (1,0)) (D (0,1)) v := by
    have hd : fderiv ℝ (P.reparam φ).param p = _ := fderiv_comp (g := P.param) (f := φ.toFun) p
      (P.smooth.differentiable (by decide) (φ.toFun p)) (φ.smooth.differentiable (by decide) p)
    dsimp only
    rw [hd, ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,orientedVolume_comp_strip,
      mul_pos_iff_of_pos_left (φ.positive p hp)]
  ext ⟨x,v⟩
  constructor
  · rintro ⟨p,hp,he,hv⟩
    exact ⟨_,φ.bijective.mapsTo hp,he,(vol p hp v).mp hv⟩
  · rintro ⟨q,hq,he,hv⟩
    obtain ⟨p,hp,rfl⟩ := φ.bijective.surjOn hq
    exact ⟨p,hp,he,(vol p hp v).mpr hv⟩

/-- A positive change of square parameters retains injectivity on the closed square. -/
noncomputable def Rectangle.reparam (R : Rectangle) (φ : SquareReparam) : Rectangle where
  toSmoothPatch := R.toSmoothPatch.reparam φ
  embedding := R.embedding.comp φ.bijective.injOn φ.bijective.mapsTo

end Turaev94.RibbonGraphs
