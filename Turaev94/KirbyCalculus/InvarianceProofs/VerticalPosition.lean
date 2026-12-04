/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods

/-!
# Vertical compression of a surgery diagram

A positive affine change of height moves the whole compact pair into the middle
half of the slab. The induced link diagram keeps the crossing parameters,
depth order, signs and absolute framing of every component.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real
open scoped ContDiff

noncomputable section

/-- An affine change of height, with the same horizontal coordinates at every time. -/
def SpaceIsotopy.verticalAffine {k : ℝ} (_hk : 0 < k) (d slope : ℝ) : SpaceIsotopy where
  forward u := (u.2.1, u.2.2.1, exp (u.1 * log k) * (u.2.2.2 + u.1 * slope * u.2.1) + u.1 * d)
  backward u := (u.2.1, u.2.2.1, (u.2.2.2 - u.1 * d) / exp (u.1 * log k) - u.1 * slope * u.2.1)
  smooth := by fun_prop
  smooth_inv := by fun_prop (disch := exact fun _ ↦ exp_ne_zero _)
  left_inv t _ p := by simp
  right_inv t _ p := by simp [mul_div_cancel₀, exp_ne_zero]
  start p := by simp

@[simp]
theorem SpaceIsotopy.verticalAffine_endpoint {k : ℝ} (hk : 0 < k) (d slope : ℝ) (p : Space) :
    (verticalAffine hk d slope).forward (1,p) = (p.1,p.2.1,k * (p.2.2 + slope*p.1) + d) := by
  simp [verticalAffine, exp_log hk]

namespace FramedLinkDiagram

variable {m : ℕ} (L : FramedLinkDiagram m) {k : ℝ} (hk : 0 < k) (d slope : ℝ)

/-- Affine height change in the complex picture plane. -/
def heightChange (k d slope : ℝ) (z : ℂ) : ℂ := ⟨z.re,k * (z.im + slope*z.re) + d⟩

include hk in
private theorem heightChange_injective : Function.Injective (heightChange k d slope) := by
  intro z w he
  have hx := congrArg Complex.re he
  have hz := congrArg Complex.im he
  change z.re = w.re at hx
  change k * (z.im + slope*z.re) + d = k * (w.im + slope*w.re) + d at hz
  rw [hx] at hz
  exact Complex.ext hx (add_right_cancel (mul_left_cancel₀ hk.ne' (add_right_cancel hz)))

private theorem deriv_heightChange (i : Fin m) (t : ℝ) :
    deriv (fun s ↦ heightChange k d slope (L.plane i s)) t =
      ⟨(deriv (L.plane i) t).re,k * ((deriv (L.plane i) t).im + slope*(deriv (L.plane i) t).re)⟩ := by
  have h := ((L.smooth_plane i).differentiable (by decide) t).hasDerivAt
  have x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have z := (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).add (x.const_mul slope)).const_mul k).add_const d
  exact (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (x.prodMk z)).deriv

/-- The positive height change on the immersed, depth-labelled curves. -/
def rescaledProjection : LinkProjection m where
  plane i := heightChange k d slope ∘ L.plane i
  depth := L.depth
  smooth_plane i := Complex.equivRealProdCLM.symm.contDiff.comp
    ((Complex.reCLM.contDiff.comp (L.smooth_plane i)).prodMk
      ((contDiff_const.mul ((Complex.imCLM.contDiff.comp (L.smooth_plane i)).add
        (contDiff_const.mul (Complex.reCLM.contDiff.comp (L.smooth_plane i))))).add contDiff_const))
  smooth_depth := L.smooth_depth
  periodic_plane i t := congrArg (heightChange k d slope) (L.periodic_plane i t)
  periodic_depth := L.periodic_depth
  regular i t := by
    change deriv (fun s ↦ heightChange k d slope (L.plane i s)) t ≠ 0
    rw [deriv_heightChange]
    intro h
    have hx := congrArg Complex.re h
    have hz := congrArg Complex.im h
    change (deriv (L.plane i) t).re = 0 at hx
    have hsum := (mul_eq_zero.mp hz).resolve_left hk.ne'
    exact L.regular i t (Complex.ext hx (by simpa only [hx,mul_zero,add_zero,Complex.zero_im] using hsum))

private theorem rescaled_crossings : (L.rescaledProjection hk d slope).crossings = L.crossings := by
  ext p
  change (_ = _ ∧ _) ↔ _ = _ ∧ _
  exact and_congr_left fun _ ↦ (heightChange_injective hk d slope).eq_iff

private theorem rescaled_tangentDet (a b : LinkParameter m) :
    (L.rescaledProjection hk d slope).tangentDet a b = k * L.tangentDet a b := by
  simp only [LinkProjection.tangentDet,rescaledProjection,Function.comp_def,deriv_heightChange]
  ring

/-- A vertically rescaled regular diagram, with unchanged absolute surgery coefficients. -/
def rescaleHeight : FramedLinkDiagram m where
  toLinkProjection := L.rescaledProjection hk d slope
  embedded := by
    intro a b h
    apply L.embedded
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun p : Space ↦ p.2.1) h
    have hz := congrArg (fun p : Space ↦ p.2.2) h
    have hp : heightChange k d slope (L.projected a) = heightChange k d slope (L.projected b) :=
      Complex.ext hx hz
    exact Prod.ext (congrArg Complex.re (heightChange_injective hk d slope hp))
      (Prod.ext hy (congrArg Complex.im (heightChange_injective hk d slope hp)))
  double_points a b c ne hab hac := by
    exact L.double_points a b c ne (heightChange_injective hk d slope hab) (heightChange_injective hk d slope hac)
  transverse p hp := by
    rw [rescaled_tangentDet]
    exact mul_ne_zero hk.ne' (L.transverse p (L.rescaled_crossings hk d slope ▸ hp))
  finite_crossings := by rw [rescaled_crossings]; exact L.finite_crossings
  framing := L.framing

theorem curve_rescaleHeight (i : Fin m) (t : ℝ) :
    (L.rescaleHeight hk d slope).curve i t = (SpaceIsotopy.verticalAffine hk d slope).forward (1,L.curve i t) := by
  rw [SpaceIsotopy.verticalAffine_endpoint hk]
  rfl

theorem overcrossingSum_rescaleHeight (i j : Fin m) :
    (L.rescaleHeight hk d slope).overcrossingSum i j = L.overcrossingSum i j := by
  classical
  have hs : (L.rescaleHeight hk d slope).finite_crossings.toFinset = L.finite_crossings.toFinset :=
    Finset.ext fun p ↦ by
      simpa only [Set.Finite.mem_toFinset,rescaleHeight] using Set.ext_iff.mp (L.rescaled_crossings hk d slope) p
  unfold overcrossingSum
  rw [hs]
  apply Finset.sum_congr rfl
  intro p _
  simp only [rescaleHeight,rescaled_tangentDet,mul_pos_iff_of_pos_left hk]

@[simp]
theorem writhe_rescaleHeight (i : Fin m) : (L.rescaleHeight hk d slope).writhe i = L.writhe i :=
  L.overcrossingSum_rescaleHeight hk d slope i i

@[simp]
theorem linkingMatrix_rescaleHeight : (L.rescaleHeight hk d slope).linkingMatrix = L.linkingMatrix := by
  ext i j
  simp only [linkingMatrix,overcrossingSum_rescaleHeight]
  rfl

end FramedLinkDiagram

/-- A single vertical affine motion puts all link components and the retained graph strictly
between heights one quarter and three quarters, including for an empty pair. -/
theorem SurgeryPair.exists_vertical_compression {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {m : ℕ} (P : SurgeryPair C m) (slope : ℝ) :
    ∃ (k : ℝ) (hk : 0 < k), ∀ p ∈ range P.link.lifted ∪ P.graph.surface.support,
      ((SpaceIsotopy.verticalAffine hk (1/2) slope).forward (1,p)).2.2 ∈ Ioo (1/4 : ℝ) (3/4) := by
  let S := (⋃ i, range (P.link.curve i)) ∪ P.graph.surface.support
  have compact : IsCompact S := (isCompact_iUnion P.link.isCompact_range_curve).union
    P.graph.surface.isCompact
  let z (p : Space) := p.2.2 + slope*p.1
  have hc : Continuous z := continuous_snd.snd.add (continuous_const.mul continuous_fst)
  obtain ⟨B,hB,bound⟩ := (compact.image hc).isBounded.subset_closedBall_lt 0 0
  let k := 1 / (4 * (B + 1))
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k,hk,fun p hp ↦ ?_⟩
  have hs : p ∈ S := by
    rcases hp with ⟨⟨i,t⟩,rfl⟩ | h
    · exact Or.inl (mem_iUnion.mpr ⟨i,t.val,rfl⟩)
    · exact Or.inr h
  have hz := Metric.mem_closedBall.mp (bound (mem_image_of_mem z hs))
  rw [dist_zero_right,Real.norm_eq_abs,abs_le] at hz
  rw [SpaceIsotopy.verticalAffine_endpoint hk]
  change 1/4 < k * z p + 1/2 ∧ k * z p + 1/2 < 3/4
  dsimp [k]
  constructor <;> field_simp <;> linarith

end
end Turaev94.KirbyCalculus
