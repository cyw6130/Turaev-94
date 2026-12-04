/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.AmbientWinding
public import Turaev94.RibbonGraphs.StandardPosition.NormalCoordinates
public import Turaev94.RibbonGraphs.ProjectionProofs.SeamFraming
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Concentrated material framings of arbitrary immersed core diagrams

Away from the chosen turn intervals the actual moved ribbon has positive
picture Jacobian on its core. Inside each interval the signed width vector,
modulo core velocity, has the prescribed integer phase in normalized picture
and depth coordinates. Coupons and centerlines are fixed simultaneously.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter Function StandardPosition
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

/-- Ambient motion transports the signed material width by its spatial differential. -/
theorem moved_materialWidth (I : AmbientIsotopy) (hi : I.FixesCollars) (i : G.Strand) (t : ℝ) :
    (G.moved I hi).materialWidth i t = fderiv ℝ I.endpoint (G.coreCurve i t) (G.materialWidth i t) := by
  cases i with
  | inl b =>
    change fderiv ℝ (I.endpoint ∘ (G.band b).param) _ _ = _
    rw [fderiv_comp _ (I.differentiable_endpoint _) ((G.band b).smooth.differentiable (by decide) _)]
    rfl
  | inr j =>
    change -fderiv ℝ (I.endpoint ∘ (G.annulus j).param) _ _ = _
    rw [fderiv_comp _ (I.differentiable_endpoint _) ((G.annulus j).smooth.differentiable (by decide) _)]
    exact (map_neg (fderiv ℝ I.endpoint (G.coreCurve (.inr j) t)) _).symm

/-- Realize prescribed turn windows on any immersed core diagram with
blackboard coupons. On each window the transverse signed width is the
specified positive multiple of the helicoidal unit direction modulo the
velocity. Both plateaus have positive central picture Jacobian. -/
theorem exists_concentrated_core_framing (reg : ∀ p : G.CorePoint, G.tangent p ≠ 0)
    (black : ∀ q, (G.coupon q).IsBlackboard)
    : ∃ n : G.Strand → ℤ, ∀ (v : G.Strand → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (v i)) →
      (∀ i, v i =ᶠ[𝓝 0] fun _ ↦ 0) → (∀ i, v i =ᶠ[𝓝 1] fun _ ↦ 1) →
      ∀ S : G.Strand → Set ℝ, (∀ i, IsCompact (S i)) → (∀ i, S i ⊆ Ioo 0 1) →
      ∃ (I : AmbientIsotopy) (hi : I.FixesCollars),
      (∀ q x, x ∈ (G.coupon q).support → I.endpoint =ᶠ[𝓝 x] id) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → I.endpoint (G.coreCurve i t) = G.coreCurve i t) ∧
      (∀ i t, t ∈ S i → ∃ a r : ℝ, 0 < r ∧
        let T := deriv (G.coreCurve i) t
        let h := (Real.sqrt (pictureSpeedSq T))⁻¹
        let θ := (n i : ℝ)*(2*Real.pi)*v i t
        (G.moved I hi).materialWidth i t = a • T +
          r • ((Real.cos θ) • (h*T.2.2,0,-(h*T.1)) + (Real.sin θ) • (0,1,0))) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → v i t = 0 ∨ v i t = 1 →
        0 < projectedJacobian ((G.moved I hi).strandPatch i).param (G.strandCenter i t) := by
  obtain ⟨q,Q,J,sq,sj,per,data⟩ := G.exists_normalized_transverse_coordinates reg
  have ends (b : Fin G.bands) (e : Base) := (G.eventually_band_jacobian_pos_at_ends black b e).self_of_nhds
  obtain ⟨n,rotate⟩ := G.exists_ambient_winding_rotation Q J G.materialWidth sq sj G.contDiff_materialWidth
    (fun i t ht ↦ (data i t ht).2.2.2.2.1) (fun i t ht ↦ (data i t ht).2.2.2.2.2.1)
    (fun i t ht ↦ (data i t ht).2.2.2.2.2.2.1) (fun b e ↦ by
      have h : e.coordinate ∈ Icc (0 : ℝ) 1 := by cases e <;> norm_num [Base.coordinate]
      have d := data (.inl b) _ h
      rw [d.2.2.2.2.2.2.2,G.materialWidth_area]
      exact mul_pos d.1 (ends b e _ (by norm_num)))
    (fun j ↦ ⟨(per j).1,(per j).2,G.periodic_materialWidth j⟩)
  refine ⟨n,?_⟩
  intro v sv vlo vhi S cp ins
  obtain ⟨I,hi,germ,core,angle,pos⟩ := rotate v sv vlo vhi S cp ins
  refine ⟨I,hi,germ,core,?_,?_⟩
  · intro i t ht
    have mem : t ∈ Icc (0 : ℝ) 1 := ⟨(ins i ht).1.le,(ins i ht).2.le⟩
    obtain ⟨h,power,cq,_,_,_,nz,_⟩ := data i t mem
    let T := deriv (G.coreCurve i) t
    let b : Space := (q i t*T.2.2,0,-(q i t*T.1))
    let W := (G.moved I hi).materialWidth i t
    have area : q i t * pictureArea (picture b) (picture T) = 1 := by
      dsimp [b,pictureArea,picture,T]
      dsimp [pictureSpeedSq] at power
      linear_combination (norm := ring_nf) power
    have iq : q i t = (Real.sqrt (pictureSpeedSq T))⁻¹ := by
      have dp := pictureSpeedSq_pos (G.picture_core_velocity_ne (G.admissibleParameter_of_mem_Icc i mem) reg)
      have sd := Real.sq_sqrt dp.le
      have e : (q i t*Real.sqrt (pictureSpeedSq T))^2 = 1 := by rw [mul_pow,sd]; exact power
      have p := mul_pos h (Real.sqrt_pos.mpr dp)
      change 0 < q i t * Real.sqrt (pictureSpeedSq T) at p
      rw [← one_div,eq_div_iff (show Real.sqrt (pictureSpeedSq T) ≠ 0 from (Real.sqrt_pos.mpr dp).ne')]
      exact (sq_eq_one_iff.mp e).resolve_right (by linarith)
    let r := ‖Q i t (G.materialWidth i t)‖
    let θ := (n i : ℝ)*(2*Real.pi)*v i t
    have w : transverseCoordinates T b (q i t) W = (r : ℂ)*Complex.exp (θ*Complex.I) := by
      dsimp only [W]
      rw [← cq,G.moved_materialWidth I hi]
      exact angle i t ht
    have decomp := transverseCoordinates_decomposition area W
    rw [w] at decomp
    refine ⟨q i t * (b.1*W.2.2-b.2.2*W.1),r,norm_pos_iff.mpr nz,decomp.trans ?_⟩
    apply congrArg ((q i t * (b.1*W.2.2-b.2.2*W.1)) • T + ·)
    change ((r : ℂ)*Complex.exp (θ*Complex.I)).re • b + ((r : ℂ)*Complex.exp (θ*Complex.I)).im • (0,1,0) = _
    rw [Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,smul_add,smul_smul,smul_smul]
    simp only [b,iq,T,θ]
  · intro i t ht hv
    have eq : EqOn ((G.moved I hi).coreCurve i) (G.coreCurve i) (Icc 0 1) := by
      cases i with
      | inl b => exact fun u hu ↦ core (.inl b) u hu
      | inr j => exact fun u hu ↦ core (.inr j) u hu
    have dt := derivWithin_congr eq (eq ht)
    have ud := uniqueDiffOn_Icc_zero_one t ht
    rw [(((G.moved I hi).contDiff_coreCurve i).differentiable (by decide) _).derivWithin ud,
      ((G.contDiff_coreCurve i).differentiable (by decide) _).derivWithin ud] at dt
    have d := data i t ht
    have hp := pos i t ht hv
    rw [d.2.2.2.2.2.2.2,← G.moved_materialWidth I hi,← dt] at hp
    rw [(G.moved I hi).materialWidth_area i t] at hp
    cases i <;> exact pos_of_mul_pos_right hp d.1.le

end Turaev94.RibbonGraphs.RibbonSurface
