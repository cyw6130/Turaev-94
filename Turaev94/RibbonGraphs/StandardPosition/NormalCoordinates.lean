/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.FrameRotation
public import Turaev94.RibbonGraphs.StandardPosition.WidthSupports
public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
public import Turaev94.RibbonGraphs.ProjectionProofs.EventHeightProfile
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Material widths and normalized transverse coordinates

The width tangent uses its chart sign. This puts both charts in the convention
where the picture determinant of width followed by velocity is the oriented
Jacobian. The width and velocity vary smoothly and agree on the angular seam.

The unit right normal of the picture curve and the positive depth direction
are a transverse basis. Its first coordinate measures the projection
Jacobian with a positive scale. Band coefficients use a smooth extension
past the ends and annular coefficients are globally periodic.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Function StandardPosition
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

noncomputable section

/-- Parameter of the centerline in the corresponding patch chart. -/
def strandCenter : G.Strand → ℝ → ℝ × ℝ
  | .inl _,t => (1/2,t)
  | .inr _,t => (t,1/2)

/-- Signed width tangent with width followed by velocity in the positive order. -/
def materialWidth : G.Strand → ℝ → Space
  | .inl b,t => fderiv ℝ (G.band b).param (1/2,t) (1,0)
  | .inr j,t => -fderiv ℝ (G.annulus j).param (t,1/2) (0,1)

theorem contDiff_materialWidth (i : G.Strand) : ContDiff ℝ ∞ (G.materialWidth i) := by
  cases i with
  | inl b => exact (((G.band b).smooth.fderiv_right (by simp)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  | inr j => exact ((((G.annulus j).smooth.fderiv_right (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const).neg

theorem periodic_materialWidth (j : Fin G.annuli) : Periodic (G.materialWidth (.inr j)) 1 := by
  let A := G.annulus j
  have d (t : ℝ) : deriv (fun s ↦ A.param (t,s)) (1/2) = fderiv ℝ A.param (t,1/2) (0,1) :=
    ((A.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt (1/2)
      ((hasDerivAt_const _ t).prodMk (hasDerivAt_id _))).deriv
  intro t
  have eq : (fun s ↦ A.param (t+1,s)) =ᶠ[𝓝 (1/2 : ℝ)] (fun s ↦ A.param (t,s)) :=
    Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) fun s hs ↦ A.periodic s hs t
  exact congrArg Neg.neg ((d _).symm.trans (eq.deriv_eq.trans (d t)))

theorem core_velocity_chart (i : G.Strand) (t : ℝ) :
    deriv (G.coreCurve i) t = fderiv ℝ (G.strandPatch i).param (G.strandCenter i t)
      (match i with | .inl _ => (0,1) | .inr _ => (1,0)) := by
  cases i with
  | inl b => exact (((G.band b).smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  | inr j => exact (((G.annulus j).smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv

theorem materialWidth_area (i : G.Strand) (t : ℝ) :
    pictureArea (picture (G.materialWidth i t)) (picture (deriv (G.coreCurve i) t)) =
      projectedJacobian (G.strandPatch i).param (G.strandCenter i t) := by
  rw [G.core_velocity_chart]
  cases i with
  | inl => rfl
  | inr => dsimp [materialWidth,strandPatch,strandCenter,projectedJacobian,pictureArea,picture]; ring

theorem materialWidth_independent (i : G.Strand) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : ℝ) :
    G.materialWidth i t ≠ a • deriv (G.coreCurve i) t := by
  rw [G.core_velocity_chart]
  cases i with
  | inl b =>
    intro h
    have h' : ((1,0) : ℝ × ℝ) = a • (0,1) := (G.band b).immersion (1/2,t) ⟨by norm_num,ht⟩ (by rw [map_smul]; exact h)
    simpa using congrArg Prod.fst h'
  | inr j =>
    intro h
    have h' : -((0,1) : ℝ × ℝ) = a • (1,0) := (G.annulus j).immersion (t,1/2) ⟨ht,by norm_num⟩
      (by rw [map_neg,map_smul]; exact h)
    simpa using congrArg Prod.snd h'

theorem picture_core_velocity_ne {i : G.Strand} {t : ℝ} (ht : G.AdmissibleParameter i t)
    (reg : ∀ p : G.CorePoint, G.tangent p ≠ 0) : picture (deriv (G.coreCurve i) t) ≠ 0 := by
  let P := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have vel : deriv (G.projectedCore i) t = P (deriv (G.coreCurve i) t) :=
    (P.hasFDerivAt.comp_hasDerivAt t ((G.contDiff_coreCurve i).differentiable (by decide) _).hasDerivAt).deriv
  exact fun eq ↦ reg (G.corePointAt i t ht) ((G.tangent_corePointAt i t ht).trans (vel.trans eq))

end

end Turaev94.RibbonGraphs.RibbonSurface

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Function Filter StandardPosition
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem exists_reciprocal_picture_speed (reg : ∀ p : G.CorePoint, G.tangent p ≠ 0) :
    ∃ q : G.Strand → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (q i)) ∧ (∀ j, Periodic (q (.inr j)) 1) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → 0 < q i t ∧ (q i t)^2 * pictureSpeedSq (deriv (G.coreCurve i) t) = 1 := by
  let D i t := pictureSpeedSq (deriv (G.coreCurve i) t)
  have st i := (contDiff_infty_iff_deriv.mp (G.contDiff_coreCurve i)).2
  have sd i : ContDiff ℝ ∞ (D i) := ((st i).fst.pow 2).add ((st i).snd.snd.pow 2)
  have pos {i t} (h : G.AdmissibleParameter i t) : 0 < D i t := pictureSpeedSq_pos (G.picture_core_velocity_ne h reg)
  have algebra {d : ℝ} (hd : 0 < d) : 0 < (Real.sqrt d)⁻¹ ∧ ((Real.sqrt d)⁻¹)^2*d = 1 :=
    ⟨inv_pos.mpr (Real.sqrt_pos.mpr hd),by rw [inv_pow,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']⟩
  have each (i) : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ j, i = .inr j → Periodic q 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < q t ∧ (q t)^2*D i t = 1 := by
    cases i with
    | inl b =>
      let U := {t | 0 < D (.inl b) t}
      have op : IsOpen U := isOpen_lt continuous_const (sd _).continuous
      obtain ⟨β,sβ,_,supp,one⟩ := exists_smooth_plateau isCompact_Icc op (fun _ ht ↦ pos (i := .inl b) ht)
      let q t := β t * (Real.sqrt (D (.inl b) t))⁻¹
      refine ⟨q,contDiff_iff_contDiffAt.mpr (fun t ↦ ?_),fun _ h ↦ (by cases h),fun t ht ↦ ?_⟩
      · by_cases h : t ∈ tsupport β
        · have p : 0 < D (.inl b) t := supp h
          exact sβ.contDiffAt.mul (((sd _).contDiffAt.sqrt p.ne').inv (Real.sqrt_pos.mpr p).ne')
        · apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with u hu
          simp [q,image_eq_zero_of_notMem_tsupport hu]
      · simpa [q,(one t ht).self_of_nhds] using algebra (pos (i := .inl b) ht)
    | inr j =>
      have per : Periodic (G.coreCurve (.inr j)) 1 := (G.annulus j).periodic _ (by norm_num)
      have dp : Periodic (deriv (G.coreCurve (.inr j))) 1 := fun t ↦
        (deriv_comp_add_const _ 1 t).symm.trans (congrArg (fun f ↦ deriv f t) (funext per))
      have p (t) := pos (i := .inr j) (t := t) trivial
      exact ⟨fun t ↦ (Real.sqrt (D (.inr j) t))⁻¹,((sd _).sqrt fun t ↦ (p t).ne').inv fun t ↦
        (Real.sqrt_pos.mpr (p t)).ne',fun _ _ t ↦ by simp [D,dp t],fun t _ ↦ algebra (p t)⟩
  choose q smooth per law using each
  exact ⟨q,smooth,fun j ↦ per _ _ rfl,law⟩

/-- Every immersed picture core has normalized, smooth transverse coordinates,
periodic on annuli. The first coordinate measures signed picture area, and
the complete coefficient of the material width is nonzero. -/
theorem exists_normalized_transverse_coordinates (reg : ∀ p : G.CorePoint, G.tangent p ≠ 0) :
    ∃ (q : G.Strand → ℝ → ℝ) (Q : G.Strand → ℝ → Space →L[ℝ] ℂ) (J : G.Strand → ℝ → ℂ →L[ℝ] Space),
      (∀ i, ContDiff ℝ ∞ (Q i)) ∧ (∀ i, ContDiff ℝ ∞ (J i)) ∧
      (∀ j, Periodic (Q (.inr j)) 1 ∧ Periodic (J (.inr j)) 1) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 →
        let T := deriv (G.coreCurve i) t
        let b : Space := (q i t*T.2.2,0,-(q i t*T.1))
        0 < q i t ∧ (q i t)^2 * pictureSpeedSq T = 1 ∧ Q i t = transverseCoordinates T b (q i t) ∧
          J i t = transverseLift b ∧ LeftInverse (Q i t) (J i t) ∧ Q i t T = 0 ∧ Q i t (G.materialWidth i t) ≠ 0 ∧
          ∀ W : Space, (Q i t W).re = q i t * pictureArea (picture W) (picture T) := by
  obtain ⟨q,sq,pq,law⟩ := G.exists_reciprocal_picture_speed reg
  let T i := deriv (G.coreCurve i)
  let b (i : G.Strand) (t : ℝ) : Space := (q i t*(T i t).2.2,0,-(q i t*(T i t).1))
  let Q i t := transverseCoordinates (T i t) (b i t) (q i t)
  let J i t := transverseLift (b i t)
  have st i := (contDiff_infty_iff_deriv.mp (G.contDiff_coreCurve i)).2
  have sb i : ContDiff ℝ ∞ (b i) := ((sq i).mul (st i).snd.snd).prodMk
    (contDiff_const.prodMk ((sq i).mul (st i).fst).neg)
  refine ⟨q,Q,J,fun i ↦ contDiff_transverseCoordinates (st i) (sb i) (sq i),fun i ↦ contDiff_transverseLift (sb i),?_,?_⟩
  · intro j
    have per : Periodic (G.coreCurve (.inr j)) 1 := (G.annulus j).periodic _ (by norm_num)
    have pt : Periodic (T (.inr j)) 1 := fun t ↦
      (deriv_comp_add_const _ 1 t).symm.trans (congrArg (fun f ↦ deriv f t) (funext per))
    exact ⟨fun t ↦ by simp [Q,b,pq j t,pt t],fun t ↦ by simp [J,b,pq j t,pt t]⟩
  · intro i t ht
    obtain ⟨pos,power⟩ := law i t ht
    have area : q i t * pictureArea (picture (b i t)) (picture (T i t)) = 1 := by
      dsimp [b,pictureArea,picture,T]
      dsimp [pictureSpeedSq] at power
      linear_combination (norm := ring_nf) power
    refine ⟨pos,power,rfl,rfl,transverseCoordinates_leftInverse area,transverseCoordinates_kills_tangent area,?_,?_⟩
    · intro h
      have eq := transverseCoordinates_decomposition area (G.materialWidth i t)
      change Q i t (G.materialWidth i t) = 0 at h
      change _ = _ + transverseLift (b i t) (Q i t (G.materialWidth i t)) at eq
      rw [h,map_zero,add_zero] at eq
      exact G.materialWidth_independent i ht _ eq
    · intro W
      rw [show Q i t W = _ from transverseCoordinates_apply ..]
      dsimp [pictureArea,picture,T]
      ring

end Turaev94.RibbonGraphs.RibbonSurface
