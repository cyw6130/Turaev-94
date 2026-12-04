/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.FramingAngle
public import Turaev94.RibbonGraphs.Projection
import Mathlib.Analysis.Complex.Basic

/-!
# Coefficients of a framing along an immersed picture curve

Resolve the width tangent modulo the core tangent in the transverse basis
given by the right-hand picture normal and the depth direction. The two
coefficients never vanish together on an immersed patch. Their real part
has the sign of the picture Jacobian.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Complex
open scoped ContDiff

noncomputable section

/-- Squared speed in the picture. -/
def pictureSpeedSq (T : Space) := T.1^2 + T.2.2^2

/-- The two framing coefficients in the quotient by the tangent line.
The first coefficient measures signed transverse width in the picture. -/
def frameCoefficients (T W : Space) : ℂ :=
  ⟨(W.1*T.2.2-W.2.2*T.1) / pictureSpeedSq T,
    W.2.1 - ((W.1*T.1 + W.2.2*T.2.2) / pictureSpeedSq T)*T.2.1⟩

theorem pictureSpeedSq_pos {T : Space} (reg : picture T ≠ 0) : 0 < pictureSpeedSq T := by
  by_contra! h
  change T.1^2 + T.2.2^2 ≤ 0 at h
  apply reg
  exact Prod.ext (by change T.1 = 0; nlinarith [sq_nonneg T.2.2,sq_nonneg T.1])
    (by change T.2.2 = 0; nlinarith [sq_nonneg T.2.2,sq_nonneg T.1])

/-- The longitudinal component and these two coordinates recover the full
width tangent, including its depth. -/
theorem frameCoefficients_decomposition {T : Space} (reg : picture T ≠ 0) (W : Space) :
    W = ((W.1*T.1 + W.2.2*T.2.2) / pictureSpeedSq T) • T +
      (frameCoefficients T W).re • (T.2.2,0,-T.1) + (frameCoefficients T W).im • (0,1,0) := by
  have nz := (pictureSpeedSq_pos reg).ne'
  ext <;> simp only [frameCoefficients,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    <;> field_simp [nz] <;> dsimp [pictureSpeedSq] <;> ring

/-- An independent transverse vector gives a nonzero complex framing. -/
theorem frameCoefficients_ne_zero {T W : Space} (reg : picture T ≠ 0) (ind : ∀ a : ℝ, W ≠ a • T) :
    frameCoefficients T W ≠ 0 := by
  intro h
  exact ind _ (by simpa [h] using frameCoefficients_decomposition reg W)

theorem frameCoefficients_pos_iff {T : Space} (reg : picture T ≠ 0) (W : Space) :
    0 < (frameCoefficients T W).re ↔ 0 < pictureArea (picture W) (picture T) := by
  exact div_pos_iff_of_pos_right (pictureSpeedSq_pos reg)

/-- The coefficient function varies smoothly on every interval of projected
immersion. -/
theorem contDiffOn_frameCoefficients {T W : ℝ → Space} {U : Set ℝ}
    (st : ContDiffOn ℝ ∞ T U) (sw : ContDiffOn ℝ ∞ W U) (reg : ∀ t ∈ U, picture (T t) ≠ 0) :
    ContDiffOn ℝ ∞ (fun t ↦ frameCoefficients (T t) (W t)) U := by
  have speed : ContDiffOn ℝ ∞ (fun t ↦ pictureSpeedSq (T t)) U := (st.fst.pow 2).add (st.snd.snd.pow 2)
  have nz := fun t ht ↦ (pictureSpeedSq_pos (reg t ht)).ne'
  have a := ((sw.fst.mul st.snd.snd).sub (sw.snd.snd.mul st.fst)).div speed nz
  have b := ((sw.fst.mul st.fst).add (sw.snd.snd.mul st.snd.snd)).div speed nz
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (a.prodMk (sw.snd.fst.sub (b.mul st.snd.fst)))

/-- The order of the two chart tangents is reversed for radial width on an
annulus. Negating that width records the same Jacobian convention. -/
theorem projectedJacobian_eq_speed_mul_real (P : SmoothPatch) {p : ℝ × ℝ} (hp : p ∈ unitSquare)
    (widthFirst : Bool) :
    let L := fderiv ℝ P.param p
    let T := if widthFirst then L (0,1) else L (1,0)
    let W := if widthFirst then L (1,0) else -L (0,1)
    picture T ≠ 0 → projectedJacobian P.param p = pictureSpeedSq T * (frameCoefficients T W).re ∧
      frameCoefficients T W ≠ 0 := by
  intro L T W reg
  have area : projectedJacobian P.param p = pictureArea (picture W) (picture T) := by
    cases widthFirst <;> dsimp [T,W,projectedJacobian,pictureArea,picture]
    ring
  refine ⟨?_,frameCoefficients_ne_zero reg ?_⟩
  · rw [area]
    change _ = pictureSpeedSq T * (_ / pictureSpeedSq T)
    field_simp [(pictureSpeedSq_pos reg).ne']
    rfl
  · intro a h
    have ij := P.immersion p hp
    cases widthFirst with
    | true =>
      have eq : ((1,0) : ℝ × ℝ) = a • (0,1) := ij (by rw [map_smul]; exact h)
      simpa using congrArg Prod.fst eq
    | false =>
      have eq : -((0,1) : ℝ × ℝ) = a • (1,0) := ij (by rw [map_neg,map_smul]; exact h)
      simpa using congrArg Prod.snd eq


end

end Turaev94.RibbonGraphs.StandardPosition
