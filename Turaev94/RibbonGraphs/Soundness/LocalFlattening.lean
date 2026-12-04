/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.DepthTranslation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.LinearCombination

/-!
# Flattening a blackboard patch near an interior cut

The picture coordinates give a local chart on the entire ribbon patch. Its
depth in this chart extends near the chosen point to a smooth displacement
supported inside any prescribed picture neighborhood. The associated
ambient translation flattens the patch there and fixes both boundary planes.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

noncomputable section

private def pictureLinear : Space →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The blackboard condition depends only on the projected chart. -/
theorem SmoothPatch.IsBlackboard.of_picture_eq {P Q : SmoothPatch} (h : P.IsBlackboard)
    (he : picture ∘ Q.param = picture ∘ P.param) : Q.IsBlackboard := by
  intro p hp
  have projected (A : SmoothPatch) := pictureLinear.hasFDerivAt.comp p
    ((A.smooth.differentiable (by decide)) p).hasFDerivAt
  have same : pictureLinear.comp (fderiv ℝ Q.param p) = pictureLinear.comp (fderiv ℝ P.param p) := by
    apply (projected Q).unique
    change HasFDerivAt (picture ∘ Q.param) _ p
    rw [he]
    exact projected P
  exact (show pictureArea (picture (fderiv ℝ Q.param p (1, 0))) (picture (fderiv ℝ Q.param p (0, 1))) =
      pictureArea (picture (fderiv ℝ P.param p (1, 0))) (picture (fderiv ℝ P.param p (0, 1))) from
    congrArg₂ pictureArea (DFunLike.congr_fun same (1,0)) (DFunLike.congr_fun same (0,1))) ▸ h p hp

private theorem invertible_of_pictureArea (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (h : 0 < pictureArea (L (1, 0)) (L (0, 1))) : L.IsInvertible := by
  let a := L (1, 0)
  let b := L (0, 1)
  have ker : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x, y⟩ zero
    change L (x, y) = 0 at zero
    have heq : x • a + y • b = 0 := by
      change x • L (1, 0) + y • L (0, 1) = 0
      rw [← map_smul, ← map_smul, ← map_add]
      simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
        add_zero, zero_add] using zero
    have hx : x * a.1 + y * b.1 = 0 := congrArg Prod.fst heq
    have hy : x * a.2 + y * b.2 = 0 := congrArg Prod.snd heq
    have xdet : x * pictureArea a b = 0 := by
      unfold pictureArea
      linear_combination b.2 * hx - b.1 * hy
    have ydet : y * pictureArea a b = 0 := by
      unfold pictureArea
      linear_combination a.1 * hy - a.2 * hx
    exact Prod.ext ((mul_eq_zero.mp xdet).resolve_right h.ne')
      ((mul_eq_zero.mp ydet).resolve_right h.ne')
  have onto := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)
  exact ⟨ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr onto),
    ContinuousLinearEquiv.coe_ofBijective ..⟩

/-- Picture coordinates are nonsingular on a blackboard patch, including its edges. -/
theorem SmoothPatch.IsBlackboard.isInvertible_fderiv_picture {P : SmoothPatch}
    (h : P.IsBlackboard) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (fderiv ℝ (picture ∘ P.param) p).IsInvertible := by
  have hd := pictureLinear.hasFDerivAt.comp p ((P.smooth.differentiable (by decide)) p).hasFDerivAt
  apply invertible_of_pictureArea
  change 0 < pictureArea (fderiv ℝ (pictureLinear ∘ P.param) p (1, 0))
    (fderiv ℝ (pictureLinear ∘ P.param) p (0, 1))
  rw [hd.fderiv]
  exact h p hp

private theorem exists_smooth_depth {P : SmoothPatch} (h : P.IsBlackboard)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    ∃ depth : ℝ × ℝ → ℝ,
      (∀ᶠ y in 𝓝 (picture (P.param p)), ContDiffAt ℝ ∞ depth y) ∧
      ∀ᶠ q in 𝓝 p, depth (picture (P.param q)) = (P.param q).2.1 := by
  let f := picture ∘ P.param
  have smooth : ContDiff ℝ ∞ f := pictureLinear.contDiff.comp P.smooth
  obtain ⟨L, hL⟩ := h.isInvertible_fderiv_picture hp
  have hd : HasFDerivAt f (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
    hL.symm ▸ ((smooth.differentiable (by decide)) p).hasFDerivAt
  let j := smooth.contDiffAt.toOpenPartialHomeomorph f hd (by decide)
  have hsrc : p ∈ j.source := smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hd _
  have htgt := j.map_source hsrc
  have reg : ∀ᶠ q in 𝓝 p, (fderiv ℝ f q).IsInvertible :=
    (smooth.continuous_fderiv (by decide)).continuousAt.tendsto.eventually
      (h.isInvertible_fderiv_picture hp).eventually_nhds
  have invCont : Tendsto j.symm (𝓝 (f p)) (𝓝 p) := by
    change Tendsto j.symm (𝓝 (j p)) (𝓝 p)
    simpa only [j.left_inv hsrc] using (j.symm.continuousAt htgt).tendsto
  have reg' := invCont.eventually reg
  refine ⟨fun y ↦ (P.param (j.symm y)).2.1, ?_, ?_⟩
  · filter_upwards [reg', j.open_target.mem_nhds htgt] with y inv hy
    obtain ⟨A, hA⟩ := inv
    have der : HasFDerivAt f (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (j.symm y) :=
      hA.symm ▸ ((smooth.differentiable (by decide)) _).hasFDerivAt
    exact (P.smooth.contDiffAt.comp y (j.contDiffAt_symm hy der smooth.contDiffAt)).snd.fst
  · filter_upwards [j.open_source.mem_nhds hsrc] with q hq
    exact congrArg (fun a ↦ (P.param a).2.1) (j.left_inv hq)

/-- Flatten a germ of the actual patch by a collared ambient isotopy. The displacement
vanishes outside the specified neighborhood in the picture plane. -/
theorem SmoothPatch.IsBlackboard.exists_flattening_depthTranslation {P : SmoothPatch}
    (h : P.IsBlackboard) {p : ℝ × ℝ} (hp : p ∈ unitSquare)
    (hz : (P.param p).2.2 ∈ Ioo 0 1) {U : Set (ℝ × ℝ)}
    (hU : U ∈ 𝓝 (picture (P.param p))) :
    ∃ b : DepthTranslation, tsupport b.offset ⊆ U ∧
      ∀ᶠ q in 𝓝 p, (b.isotopy.endpoint (P.param q)).2.1 = 0 := by
  let c := picture (P.param p)
  obtain ⟨depth, sm, localEq⟩ := exists_smooth_depth h hp
  obtain ⟨δ, hδ, hsmall⟩ := exists_between (lt_min hz.1 (sub_pos.mpr hz.2))
  have inside : c.2 ∈ Ioo δ (1-δ) :=
    ⟨lt_of_lt_of_le hsmall (min_le_left ..), by
      have := lt_of_lt_of_le hsmall (min_le_right ..)
      change (P.param p).2.2 < 1-δ
      linarith⟩
  let V := {q : ℝ × ℝ | ContDiffAt ℝ ∞ depth q} ∩ U ∩ {q | q.2 ∈ Ioo δ (1-δ)}
  have hV : V ∈ 𝓝 c := inter_mem (inter_mem sm hU)
    (continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds inside.1 inside.2))
  obtain ⟨bump, supp, _, sb, _, center⟩ := exists_contDiff_tsupport_subset (n := ⊤) hV
  let cutoff (y : ℝ × ℝ) := Real.smoothTransition (2 * bump y)
  have sc : ContDiff ℝ ∞ cutoff := Real.smoothTransition.contDiff.comp (contDiff_const.mul sb)
  let offset (y : ℝ × ℝ) := -(cutoff y * depth y)
  have vanishes {y} (hy : y ∉ tsupport bump) : offset y = 0 := by
    simp only [offset, cutoff, image_eq_zero_of_notMem_tsupport hy, mul_zero,
      Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, neg_zero]
  have small : tsupport offset ⊆ tsupport bump :=
    closure_minimal (fun y hy ↦ not_not.mp (fun hn ↦ hy (vanishes hn))) isClosed_closure
  have so : ContDiff ℝ ∞ offset := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport bump
    · exact (sc.contDiffAt.mul (supp hy).1.1).neg
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun ho ↦ hy (small ho)))
  let translation : DepthTranslation :=
    ⟨offset, so, δ, hδ, fun x z hc ↦ vanishes fun hm ↦ by
      have hem := (supp hm).2
      rcases hc with lo | hi
      · exact lo.asymm hem.1
      · exact hi.asymm hem.2⟩
  refine ⟨translation, fun y hy ↦ (supp (small hy)).1.2, ?_⟩
  have close : ∀ᶠ y in 𝓝 c, 1/2 < bump y :=
    sb.continuous.continuousAt.eventually (lt_mem_nhds (by rw [center]; norm_num))
  filter_upwards [localEq, (pictureLinear.continuous.comp P.smooth.continuous).continuousAt.tendsto close]
    with q he hc
  change (P.param q).2.1 + 1 * -(Real.smoothTransition (2 * bump (picture (P.param q))) *
    depth (picture (P.param q))) = 0
  rw [Real.smoothTransition.one_of_one_le (by change 1/2 < bump (picture (P.param q)) at hc; linarith),
    he, one_mul, one_mul, add_neg_cancel]

end

end Turaev94.RibbonGraphs
