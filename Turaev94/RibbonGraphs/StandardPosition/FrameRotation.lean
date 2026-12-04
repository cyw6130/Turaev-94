/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.FrameCoefficients
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Rotations in the transverse quotient of a core tangent

Two linear maps resolve the quotient into complex coefficients and lift those
coefficients back to space. Rotation in this quotient fixes the core velocity.
The lifted rotations compose by addition of their angles and depend smoothly
on all the data.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Function
open scoped ContDiff

noncomputable section

/-- Lift multiplication by a complex phase to a map fixing the kernel of
the coefficient projection. -/
def frameRotation (Q : Space →L[ℝ] ℂ) (J : ℂ →L[ℝ] Space) (θ : ℝ) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space +
    J.comp (((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (θ*Complex.I)-1)).comp Q)

theorem frameRotation_apply (Q : Space →L[ℝ] ℂ) (J : ℂ →L[ℝ] Space) (θ : ℝ) (v : Space) :
    frameRotation Q J θ v = v + J ((Complex.exp (θ*Complex.I)-1)*Q v) := rfl

theorem frameRotation_zero (Q : Space →L[ℝ] ℂ) (J : ℂ →L[ℝ] Space) :
    frameRotation Q J 0 = ContinuousLinearMap.id ℝ Space := by
  apply ContinuousLinearMap.ext
  intro v
  simp [frameRotation_apply]

theorem frameRotation_fix {Q : Space →L[ℝ] ℂ} (J : ℂ →L[ℝ] Space) (θ : ℝ) {v : Space}
    (hv : Q v = 0) : frameRotation Q J θ v = v := by simp [frameRotation_apply,hv]

theorem coefficients_frameRotation {Q : Space →L[ℝ] ℂ} {J : ℂ →L[ℝ] Space}
    (inv : LeftInverse Q J) (θ : ℝ) (v : Space) : Q (frameRotation Q J θ v) = Q v * Complex.exp (θ*Complex.I) := by
  rw [frameRotation_apply,map_add,inv]
  ring

theorem frameRotation_comp {Q : Space →L[ℝ] ℂ} {J : ℂ →L[ℝ] Space}
    (inv : LeftInverse Q J) (θ φ : ℝ) :
    (frameRotation Q J θ).comp (frameRotation Q J φ) = frameRotation Q J (θ+φ) := by
  apply ContinuousLinearMap.ext
  intro v
  change frameRotation Q J θ (frameRotation Q J φ v) = _
  rw [frameRotation_apply,coefficients_frameRotation inv,frameRotation_apply,frameRotation_apply,
    add_assoc,← map_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  congr 2
  ring

/-- Smooth dependence of the ambient linear rotation on the time, the strand
parameter and the transverse coordinates. -/
theorem contDiff_frameRotation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → Space →L[ℝ] ℂ} {J : E → ℂ →L[ℝ] Space} {θ : E → ℝ}
    (hq : ContDiff ℝ ∞ Q) (hj : ContDiff ℝ ∞ J) (ha : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun p ↦ frameRotation (Q p) (J p) (θ p)) := by
  have e : ContDiff ℝ ∞ (fun p ↦ Complex.exp (θ p*Complex.I)-1) :=
    (((show ContDiff ℂ ∞ Complex.exp from Complex.contDiff_exp).restrict_scalars ℝ).comp ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const)).sub contDiff_const
  exact contDiff_const.add (hj.clm_comp (((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp e).clm_comp hq))

/-- Reconstruct the two chosen transverse directions, one given in space
and the other the positive depth direction. -/
def transverseLift (b : Space) : ℂ →L[ℝ] Space :=
  Complex.reCLM.smulRight b + Complex.imCLM.smulRight (0,1,0)

/-- Complex coordinates modulo the tangent, relative to a chosen transverse
direction and the positive depth vector. The parameter records the reciprocal
of the oriented projected area of the transverse direction and tangent. -/
def transverseCoordinates (T b : Space) (q : ℝ) : Space →L[ℝ] ℂ :=
  let xCoord := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yCoord := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let zCoord := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let realPart : Space →L[ℝ] ℝ := q • (T.2.2 • xCoord - T.1 • zCoord)
  let longitudinal := q • (b.1 • zCoord - b.2.2 • xCoord)
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (realPart.prod (yCoord - b.2.1 • realPart - T.2.1 • longitudinal))

theorem transverseCoordinates_apply (T b W : Space) (q : ℝ) :
    transverseCoordinates T b q W = Complex.mk
      (q*(T.2.2*W.1-T.1*W.2.2))
      (W.2.1-b.2.1*(q*(T.2.2*W.1-T.1*W.2.2))-T.2.1*(q*(b.1*W.2.2-b.2.2*W.1))) := rfl

theorem contDiff_transverseLift {b : ℝ → Space} (sb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun t ↦ transverseLift (b t)) :=
  (contDiff_const.smulRight sb).add contDiff_const

theorem contDiff_transverseCoordinates {T b : ℝ → Space} {q : ℝ → ℝ}
    (st : ContDiff ℝ ∞ T) (sb : ContDiff ℝ ∞ b) (sq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun t ↦ transverseCoordinates (T t) (b t) (q t)) := by
  dsimp only [transverseCoordinates]
  let dx := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let dy := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let dz := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have sr := sq.smul ((st.snd.snd.smul (contDiff_const (c := dx))).sub (st.fst.smul (contDiff_const (c := dz))))
  have sl := sq.smul ((sb.fst.smul (contDiff_const (c := dz))).sub (sb.snd.snd.smul (contDiff_const (c := dx))))
  have si := ((contDiff_const (c := dy)).sub (sb.snd.fst.smul sr)).sub (st.snd.fst.smul sl)
  let M := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Space) (F := ℝ) (G := ℝ) ℝ
  exact contDiff_const.clm_comp (M.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (sr.prodMk si))

theorem transverseCoordinates_kills_tangent {T b : Space} {q : ℝ}
    (area : q*pictureArea (picture b) (picture T) = 1) : transverseCoordinates T b q T = 0 := by
  rw [transverseCoordinates_apply]
  apply Complex.ext
  · change q*(_-_) = 0
    ring
  · change _ - _ - _ = 0
    dsimp [pictureArea,picture] at area
    linear_combination (norm := ring_nf) -T.2.1 * area

theorem transverseCoordinates_decomposition {T b : Space} {q : ℝ}
    (area : q*pictureArea (picture b) (picture T) = 1) (W : Space) :
    W = (q * (b.1*W.2.2-b.2.2*W.1)) • T + transverseLift b (transverseCoordinates T b q W) := by
  dsimp only [pictureArea,picture] at area
  rw [transverseCoordinates_apply]
  apply Prod.ext
  · change W.1 = _*T.1 + (_*b.1 + _*0)
    dsimp
    linear_combination (norm := ring_nf) -W.1 * area
  apply Prod.ext
  · change W.2.1 = _*T.2.1 + (_*b.2.1 + _*1)
    dsimp
    ring
  · change W.2.2 = _*T.2.2 + (_*b.2.2 + _*0)
    dsimp
    linear_combination (norm := ring_nf) -W.2.2 * area

theorem transverseCoordinates_leftInverse {T b : Space} {q : ℝ}
    (area : q*pictureArea (picture b) (picture T) = 1) :
    LeftInverse (transverseCoordinates T b q) (transverseLift b) := by
  intro z
  rw [transverseCoordinates_apply]
  change Complex.mk (q*(T.2.2*(z.re*b.1+z.im*0)-T.1*(z.re*b.2.2+z.im*0))) _ = z
  apply Complex.ext
  · dsimp [pictureArea,picture] at area
    linear_combination (norm := ring_nf) z.re * area
  · change z.re*b.2.1+z.im*1-b.2.1*(q*(T.2.2*(z.re*b.1+z.im*0)-T.1*(z.re*b.2.2+z.im*0))) -
        T.2.1*(q*(b.1*(z.re*b.2.2+z.im*0)-b.2.2*(z.re*b.1+z.im*0))) = z.im
    dsimp [pictureArea,picture] at area
    linear_combination (norm := ring_nf) -(b.2.1*z.re) * area

end

end Turaev94.RibbonGraphs.StandardPosition
