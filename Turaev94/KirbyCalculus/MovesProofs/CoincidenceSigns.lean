/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.LinkCoincidences
import Turaev94.RibbonGraphs.RealizationProofs.Orientation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Orientation of a coincidence of two moving curves

In time and the two angular coordinates, the three columns are the relative
velocity, the tangent to the first curve and the negative tangent to the
second. The depth-first coordinates of the crossing integral preserve the
orientation of ambient three-space.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.FramedLinkDiagram

open RibbonGraphs Set Function
open scoped ContDiff

private abbrev Cube := Fin 3 → ℝ

/-- The local sign of a coincidence is computed by the oriented volume of
the relative velocity and the two oriented angular tangents. -/
theorem det_homotopyDisplacement (f g : ℝ × ℝ → Space) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Fin 3 → ℝ) :
    (fderiv ℝ (homotopyDisplacement f g) x).det =
      orientedVolume (deriv (fun t ↦ f (t,x 1)) (x 0) - deriv (fun t ↦ g (t,x 2)) (x 0))
        (deriv (fun u ↦ f (x 0,u)) (x 1)) (-deriv (fun v ↦ g (x 0,v)) (x 2)) := by
  let F (x : Cube) := f (x 0,x 1)
  let G (x : Cube) := g (x 0,x 2)
  let pr (j : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  have hF := (hf.differentiable (by simp) (x 0,x 1)).hasFDerivAt
  have hG := (hg.differentiable (by simp) (x 0,x 2)).hasFDerivAt
  let A := fderiv ℝ f (x 0,x 1)
  let B := fderiv ℝ g (x 0,x 2)
  have f₀ : deriv (fun t ↦ f (t,x 1)) (x 0) = A (1,0) := by
    exact (hF.comp_hasDerivAt (x 0) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  have g₀ : deriv (fun t ↦ g (t,x 2)) (x 0) = B (1,0) :=
    (hG.comp_hasDerivAt (x 0) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  have f₁ : deriv (fun u ↦ f (x 0,u)) (x 1) = A (0,1) :=
    (hF.comp_hasDerivAt (x 1) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  have g₂ : deriv (fun v ↦ g (x 0,v)) (x 2) = B (0,1) :=
    (hG.comp_hasDerivAt (x 2) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  let D := A.comp ((pr 0).prod (pr 1)) - B.comp ((pr 0).prod (pr 2))
  have der : HasFDerivAt (fun y ↦ F y-G y) D x :=
    (hF.comp x ((pr 0).hasFDerivAt.prodMk (pr 1).hasFDerivAt)).sub
      (hG.comp x ((pr 0).hasFDerivAt.prodMk (pr 2).hasFDerivAt))
  let u := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let v := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let w := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let E : Space →L[ℝ] Cube := ContinuousLinearMap.pi ![-v,u,w]
  have repr : homotopyDisplacement f g = E ∘ (fun y ↦ F y-G y) := by
    funext y i
    fin_cases i <;> simp [homotopyDisplacement,E,F,G,u,v,w]
  rw [repr,(E.hasFDerivAt.comp x der).fderiv,f₀,g₀,f₁,g₂]
  change (E.comp D).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)),LinearMap.toMatrix_eq_toMatrix',Matrix.det_fin_three]
  have az : A (0,0) = 0 := A.map_zero
  have bz : B (0,0) = 0 := B.map_zero
  simp [LinearMap.toMatrix'_apply,pr,D,E,u,v,w,orientedVolume,az,bz]
  ring

end Turaev94.KirbyCalculus.FramedLinkDiagram
