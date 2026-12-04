/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponJets
public import Turaev94.RibbonGraphs.Completeness.CouponBall

/-!
# Orthonormalizing a moving coupon jet

Keep the center fixed and deform the two columns of the spatial derivative
to their ordered Gram–Schmidt frame. The change of parameter is upper triangular
with positive diagonal throughout. In particular the tangent rectangle remains
embedded at every time and scale of this deformation.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

private def coordinatesCLM : Space →L[ℝ] FrameSpace :=
  LinearMap.toContinuousLinearMap {
    toFun := coordinates
    map_add' := by intro p q; ext j; fin_cases j <;> rfl
    map_smul' := by intro r p; ext j; fin_cases j <;> rfl }

private theorem coordinatesCLM_injective : Function.Injective coordinatesCLM :=
  fun _ _ h ↦ (ambientPoint_coordinates _).symm.trans ((congrArg ambientPoint h).trans (ambientPoint_coordinates _))

private def coeff (a b : FrameSpace) : ℝ := ⟪a, b⟫ / ‖a‖ ^ 2

private def ortho (a b : FrameSpace) : FrameSpace := b - coeff a b • a

private def factor (s : ℝ) (a : FrameSpace) : ℝ := (1-s) + s / ‖a‖

private theorem factor_pos {s : ℝ} (hs : s ∈ Icc 0 1) {a : FrameSpace} (ha : a ≠ 0) :
    0 < factor s a := by
  by_cases hz : s = 0
  · simp [factor, hz]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (div_pos (lt_of_le_of_ne hs.1 (Ne.symm hz)) (norm_pos_iff.mpr ha))

private theorem inner_ortho {a : FrameSpace} (ha : a ≠ 0) (b : FrameSpace) :
    ⟪a, ortho a b⟫ = (0 : ℝ) := by
  rw [ortho, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, coeff,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)), sub_self]

/-- Smoothly deform the jet of the transported coupon at the center of its chart
to a pair of orthonormal tangent directions. The two columns at every intermediate
stage parametrize a plane injectively. -/
theorem exists_orthonormal_jet_homotopy (I : AmbientIsotopy) (P : Coupon) (hs : P.support ⊆ slab) :
    let F (q : ℝ × (ℝ × ℝ)) := I.forward (q.1, P.param q.2)
    ∃ u v : ℝ × ℝ → FrameSpace,
      ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ ∞ v (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ t, u (t,0) = coordinates (fderiv ℝ F (t,Coupon.chartCenter) (0,(1,0))) ∧
        v (t,0) = coordinates (fderiv ℝ F (t,Coupon.chartCenter) (0,(0,1)))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        Function.Injective (fun p : ℝ × ℝ ↦ p.1 • u (t,s) + p.2 • v (t,s))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u (t,1)‖ = 1 ∧ ‖v (t,1)‖ = 1 ∧ ⟪u (t,1), v (t,1)⟫ = (0 : ℝ) := by
  intro F
  have hF : ContDiff ℝ ∞ F := I.smooth.comp (contDiff_fst.prodMk (P.smooth.comp contDiff_snd))
  let L (t : ℝ) := coordinatesCLM.comp ((fderiv ℝ F (t,Coupon.chartCenter)).comp
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
  let a (t : ℝ) := L t (1,0)
  let b (t : ℝ) := L t (0,1)
  have linj (t : ℝ) (ht : t ∈ Icc 0 1) : Function.Injective (L t) := by
    let Q := (I.atTime t ht).mapCoupon P hs
    have eq : Q.param = F ∘ Prod.mk t := funext fun x ↦ I.atTime_endpoint t ht _
    have inj := Q.immersion Coupon.chartCenter Coupon.chartCenter_mem_unitSquare
    rw [eq, ((hF.differentiable (by decide) _).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t Coupon.chartCenter)).fderiv] at inj
    exact coordinatesCLM_injective.comp inj
  have nonzero (t : ℝ) (ht : t ∈ Icc 0 1) : a t ≠ 0 ∧ ortho (a t) (b t) ≠ 0 := by
    constructor
    · intro eq
      have h := linj t ht (eq.trans (map_zero (L t)).symm)
      exact one_ne_zero (congrArg Prod.fst h)
    · intro eq
      have h := sub_eq_zero.mp eq
      have same : (L t) ((0,1) : ℝ × ℝ) = L t (coeff (a t) (b t) • (1,0)) := by
        rw [map_smul]; exact h
      have bad := congrArg Prod.snd (linj t ht same)
      simp at bad
  let k (t : ℝ) := coeff (a t) (b t)
  let z (t : ℝ) := ortho (a t) (b t)
  let u (q : ℝ × ℝ) := factor q.2 (a q.1) • a q.1
  let v (q : ℝ × ℝ) := factor q.2 (z q.1) • z q.1 + ((1-q.2)*k q.1) • a q.1
  have smoothCol (p : ℝ × ℝ) : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ L q.1 p) :=
    coordinatesCLM.contDiff.comp ((hF.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_const))
  let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have ha : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ a q.1) S := (smoothCol _).contDiffOn
  have hb : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ b q.1) S := (smoothCol _).contDiffOn
  have na := ha.norm ℝ (fun q hq ↦ (nonzero q.1 hq.1).1)
  have hk : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ k q.1) S :=
    (ha.inner ℝ hb).div (na.pow 2) fun q hq ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (nonzero q.1 hq.1).1)
  have hz : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ z q.1) S := hb.sub (hk.smul ha)
  have normz := hz.norm ℝ (fun q hq ↦ (nonzero q.1 hq.1).2)
  have minus : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ 1 - q.2) S := contDiffOn_const.sub contDiff_snd.contDiffOn
  refine ⟨u, v, (minus.add (contDiff_snd.contDiffOn.div na (fun q hq ↦ norm_ne_zero_iff.mpr (nonzero q.1 hq.1).1))).smul ha,
    ((minus.add (contDiff_snd.contDiffOn.div normz (fun q hq ↦ norm_ne_zero_iff.mpr (nonzero q.1 hq.1).2))).smul hz).add
      ((minus.mul hk).smul ha), ?_, ?_, ?_⟩
  · intro t
    simp [u, v, factor, z, ortho, k, a, b, L, coordinatesCLM]
  · intro t ht s hscale p q eq
    let α := factor s (a t)
    let β := factor s (z t)
    let γ := (1-s)*k t - β*k t
    have hα : α ≠ 0 := (factor_pos hscale (nonzero t ht).1).ne'
    have hβ : β ≠ 0 := (factor_pos hscale (nonzero t ht).2).ne'
    have col₀ : u (t,s) = L t (α,0) := by
      rw [show (α, (0:ℝ)) = α • ((1,0) : ℝ × ℝ) by simp, map_smul]
    have col₁ : v (t,s) = L t (γ,β) := by
      have rep : (γ,β) = γ • ((1,0) : ℝ × ℝ) + β • (0,1) := by ext <;> simp
      rw [rep, map_add, map_smul, map_smul]
      change β • (b t - k t • a t) + ((1-s)*k t) • a t = γ • a t + β • b t
      dsimp [γ]
      module
    change p.1 • u (t,s) + p.2 • v (t,s) = q.1 • u (t,s) + q.2 • v (t,s) at eq
    rw [col₀, col₁, ← map_smul, ← map_smul, ← map_add, ← map_smul, ← map_smul, ← map_add] at eq
    have hh := linj t ht eq
    have h₂ : p.2 = q.2 := mul_right_cancel₀ hβ (by simpa using congrArg Prod.snd hh)
    have h₁ := congrArg Prod.fst hh
    change p.1 * α + p.2 * γ = q.1 * α + q.2 * γ at h₁
    rw [h₂] at h₁
    exact Prod.ext (mul_right_cancel₀ hα (add_right_cancel h₁)) h₂
  · intro t ht
    obtain ⟨hn, hm⟩ := nonzero t ht
    have hz' : ‖z t‖ ≠ 0 := norm_ne_zero_iff.mpr hm
    have ha' : ‖a t‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    simp [u, v, factor, norm_smul, ha', hz', z,
      real_inner_smul_left, real_inner_smul_right, inner_ortho hn]

end

end Turaev94.RibbonGraphs.CouponFrame
