/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.CollarStretch
public import Turaev94.RibbonGraphs.CategoryProofs.ShearTransport
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Tangent transport for a commuting compression and shear

Agreement of the two composites throughout the closed slab determines
their derivatives even at the boundary planes. Thus the placing shear
also intertwines the positive transverse half-spaces of every chart.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

/-- The equality of point maps comparing a layer placement and a column placement. -/
def InterchangeSquare (I : AmbientIsotopy) (a : ℝ) (f g : ℝ → ℝ) : Prop :=
  EqOn (I.endpoint ∘ compressHeight a ∘ lateralShift f) (lateralShift g ∘ compressHeight a) slab

theorem InterchangeSquare.tangent {I : AmbientIsotopy} {a : ℝ} {f g : ℝ → ℝ}
    (h : InterchangeSquare I a f g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Space) (hx : x ∈ slab) (v : Space) :
    I.tangentEndpoint (compressTangent a (lateralTangent f (x,v))) =
      lateralTangent g (compressTangent a (x,v)) := by
  have unique : UniqueDiffOn ℝ slab := by
    have he : slab = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
      ext p; simp only [slab,mem_prod,mem_univ,true_and,mem_ofPred_eq]
    rw [he]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)
  have smooth : ContDiff ℝ ∞ (compressHeight a) := by unfold compressHeight; fun_prop
  have c := smooth.differentiable (by decide)
  have fd := (contDiff_lateralShift hf).differentiable (by decide)
  have gd := (contDiff_lateralShift hg).differentiable (by decide)
  have hd := fderivWithin_congr' (𝕜 := ℝ) h hx
  rw [fderivWithin_eq_fderiv (unique _ hx) ((I.differentiable_endpoint.comp (c.comp fd)) x),
    fderivWithin_eq_fderiv (unique _ hx) ((gd.comp c) x),
    fderiv_comp x (I.differentiable_endpoint _) ((c.comp fd) x),
    fderiv_comp x (c _) (fd x),fderiv_comp x (gd _) (c x)] at hd
  have hv := DFunLike.congr_fun hd v
  simp only [ContinuousLinearMap.comp_apply,lateralShift_fderiv hf,lateralShift_fderiv hg,compressHeight_derivative] at hv
  exact Prod.ext (h hx) hv

theorem InterchangeSquare.image {I : AmbientIsotopy} {a : ℝ} {f g : ℝ → ℝ}
    (h : InterchangeSquare I a f g) {S : Set Space} (hs : S ⊆ slab) :
    I.endpoint '' (compressHeight a '' (lateralShift f '' S)) = lateralShift g '' (compressHeight a '' S) :=
  (by simp only [image_image]; exact image_congr (h.mono hs))

theorem InterchangeSquare.image_tangent {I : AmbientIsotopy} {a : ℝ} {f g : ℝ → ℝ}
    (h : InterchangeSquare I a f g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {S : Set (Space × Space)} (hs : ∀ x ∈ S, x.1 ∈ slab) :
    I.tangentEndpoint '' (compressTangent a '' (lateralTangent f '' S)) = lateralTangent g '' (compressTangent a '' S) := by
  simp only [image_image]
  exact image_congr fun x hx ↦ h.tangent hf hg x.1 (hs x hx) x.2

end Turaev94.RibbonGraphs

