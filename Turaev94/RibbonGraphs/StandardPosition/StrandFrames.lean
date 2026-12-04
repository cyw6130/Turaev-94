/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Turaev94.RibbonGraphs.StandardPosition.PatchCoordinates
public import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Smooth ambient displacement derivatives on bands and annuli

If local smooth displacements vanish along a prescribed locus and have the
same prescribed derivatives there, a smooth partition of unity patches them
globally. The terms from differentiating the partition vanish on the locus.

An endomorphism killing the curve velocity acts on the displacement from a
local point of the curve. Its first derivative on the curve is independent of
the chosen local parameter retraction. This allows smooth extension of whole
families through annular angular cuts.

An embedded band supplies a real longitudinal coordinate. On an annulus both
the velocity and the prescribed endomorphism are periodic, so the derivative
extension agrees on all representatives of the angular seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Filter Function
open scoped ContDiff Topology Manifold

/-- Glue local smooth displacements with prescribed first derivatives and
zero values on a parametrized locus. The parameter type permits repeated
points, including repetitions across an angular cut. -/
theorem exists_smooth_zero_with_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (p : ι → E) (L : ι → E →L[ℝ] F)
    (loc : ∀ x : E, ∃ (U : Set E) (g : E → F), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ i, p i ∈ U → g (p i) = 0 ∧ HasFDerivAt g (L i) (p i)) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ i, g (p i) = 0 ∧ HasFDerivAt g (L i) (p i) := by
  classical
  choose U h op nb sm jet using loc
  obtain ⟨ρ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) (s := (univ : Set E)) isClosed_univ
    U op (fun x _ ↦ mem_iUnion.mpr ⟨x,nb x⟩)
  let g (x : E) := ∑ᶠ j, ρ j x • h j x
  refine ⟨g,(sub.contMDiff_finsum_smul op (fun j ↦ (sm j).contMDiffOn)).contDiff,fun i ↦ ?_⟩
  let x := p i
  let J := ρ.fintsupport x
  have localSum : g =ᶠ[𝓝 x] fun y ↦ ∑ j ∈ J, ρ j y • h j y := by
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    exact ((ρ.sum_finsupport_smul_eq_finsum y h).symm.trans
      (Finset.sum_subset hy fun j _ outside ↦ by
        have zero : ρ j y = 0 := notMem_support.mp (fun a ↦ outside ((ρ.mem_finsupport y).mpr a))
        rw [zero,zero_smul]))
  have atJ (j) (hj : j ∈ J) := jet j i (sub j ((ρ.mem_fintsupport_iff x j).mp hj))
  have zero : g x = 0 := localSum.self_of_nhds.trans (Finset.sum_eq_zero fun j hj ↦ by
    rw [(atJ j hj).1,smul_zero])
  have hd (j) (hj : j ∈ J) : HasFDerivAt (fun y ↦ ρ j y • h j y) (ρ j x • L i) x := by
    have a := ((ρ j).contMDiff.contDiff.differentiable (by decide) x).hasFDerivAt.smul (atJ j hj).2
    rw [show h j x = 0 from (atJ j hj).1,ContinuousLinearMap.smulRight_zero,add_zero] at a
    exact a.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have d := HasFDerivAt.fun_sum hd
  have total : ∑ j ∈ J, ρ j x • L i = L i := by
    rw [← Finset.sum_smul,ρ.sum_finsupport' x trivial (ρ.finsupport_subset_fintsupport x),one_smul]
  exact ⟨zero,(total ▸ d).congr_of_eventuallyEq localSum⟩

end Turaev94.RibbonGraphs.StandardPosition

namespace Turaev94.RibbonGraphs.StandardPosition

open Set Filter Function
open scoped ContDiff Topology

/-- Extend a family of endomorphisms killing the curve tangent as derivatives
of ambient displacements which fix the curve pointwise. Local coordinates may
use angular translates, provided the curve and endomorphisms agree there. -/
theorem exists_frame_displacement (γ : ℝ → Space) (sm : ContDiff ℝ ∞ γ)
    (A : ℝ → ℝ → Space →L[ℝ] Space) (smooth : ContDiff ℝ ∞ (uncurry A))
    (coords : ∀ x ∈ γ '' Icc 0 1, ∃ (s : Space → ℝ) (W : Set Space), W ∈ 𝓝 x ∧
      ContDiffOn ℝ ∞ s W ∧ ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ W →
        γ (s (γ u)) = γ u ∧ (∀ a, A a (s (γ u)) = A a u) ∧
        ∀ a, A a u (deriv γ (s (γ u))) = 0) :
    ∃ g : ℝ → Space → Space, ContDiff ℝ ∞ (uncurry g) ∧
      ∀ a u, u ∈ Icc (0 : ℝ) 1 → g a (γ u) = 0 ∧ HasFDerivAt (g a) (A a u) (γ u) := by
  let K := γ '' Icc 0 1
  let π := ContinuousLinearMap.snd ℝ ℝ Space
  let p (i : ℝ × Icc (0 : ℝ) 1) := (i.1,γ i.2)
  let L (i : ℝ × Icc (0 : ℝ) 1) := (A i.1 i.2).comp π
  obtain ⟨g,hg,jet⟩ := exists_smooth_zero_with_fderiv p L (by
    intro x
    by_cases hx : x.2 ∈ K
    · obtain ⟨s,W,nb,sw,eq⟩ := coords _ hx
      let U : Set (ℝ × Space) := Prod.snd ⁻¹' interior W
      have op : IsOpen U := isOpen_interior.preimage continuous_snd
      let τ (y : ℝ × Space) := s y.2
      let g (y : ℝ × Space) := A y.1 (τ y) (y.2 - γ (τ y))
      have cs : ContDiffOn ℝ ∞ τ U := sw.comp contDiff_snd.contDiffOn fun _ hy ↦ interior_subset hy
      have coef : ContDiffOn ℝ ∞ (fun y : ℝ × Space ↦ A y.1 (τ y)) U :=
        smooth.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk cs)
      refine ⟨U,g,op,mem_interior_iff_mem_nhds.mpr nb,
        coef.clm_apply (contDiff_snd.contDiffOn.sub (sm.comp_contDiffOn cs)),?_⟩
      intro i hi
      have inW : γ i.2 ∈ W := interior_subset hi
      obtain ⟨value,coeff,kills⟩ := eq _ i.2.property inW
      have val : γ (τ (p i)) = γ i.2 := value
      have atx := op.mem_nhds hi
      have ct := (cs.contDiffAt atx).differentiableAt (by decide)
      have d := (coef.contDiffAt atx).differentiableAt (by decide)
      let D := fderiv ℝ τ (p i)
      have dv := (sm.differentiable (by decide) (τ (p i))).hasDerivAt.hasFDerivAt.comp (p i) ct.hasFDerivAt
      have row := d.hasFDerivAt.clm_apply (π.hasFDerivAt.sub dv)
      have zero : (p i).2 - γ (τ (p i)) = 0 := sub_eq_zero.mpr val.symm
      refine ⟨by change A _ _ ((p i).2 - _) = 0; rw [zero,map_zero],?_⟩
      convert row using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro v
      change A i.1 i.2 v.2 = A i.1 (s (γ i.2)) (v.2 - D v • deriv γ (s (γ i.2))) +
        (fderiv ℝ (fun y ↦ A y.1 (τ y)) (p i) v) ((p i).2 - γ (τ (p i)))
      rw [coeff,map_sub,map_smul,kills,smul_zero,sub_zero,zero,map_zero,add_zero]
    · let U : Set (ℝ × Space) := Prod.snd ⁻¹' Kᶜ
      have op : IsOpen U := (isCompact_Icc.image sm.continuous).isClosed.isOpen_compl.preimage continuous_snd
      exact ⟨U,fun _ ↦ 0,op,hx,contDiff_const.contDiffOn,
        fun i hi ↦ (hi ⟨i.2.val,i.2.property,rfl⟩).elim⟩)
  refine ⟨curry g,hg,fun a u hu ↦ ?_⟩
  let i : ℝ × Icc (0 : ℝ) 1 := (a,⟨u,hu⟩)
  exact ⟨(jet i).1,(jet i).2.comp (γ u) ((hasFDerivAt_const a (γ u)).prodMk (hasFDerivAt_id _))⟩

end Turaev94.RibbonGraphs.StandardPosition

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter Function
open scoped ContDiff Topology

/-- Extend an infinitesimal frame change from a strand to ambient space,
fixing all points on its centerline and prescribing all three spatial
derivatives there. -/
theorem exists_strand_frame_displacement {k l : ℕ} (G : RibbonSurface k l) (i : G.Strand)
    (A : ℝ → ℝ → Space →L[ℝ] Space) (sm : ContDiff ℝ ∞ (uncurry A))
    (kill : ∀ a u, u ∈ Icc (0 : ℝ) 1 → A a u (deriv (G.coreCurve i) u) = 0)
    (per : ∀ j, i = .inr j → ∀ a, Periodic (A a) 1) :
    ∃ g : ℝ → Space → Space, ContDiff ℝ ∞ (uncurry g) ∧ ∀ a u, u ∈ Icc (0 : ℝ) 1 →
      g a (G.coreCurve i u) = 0 ∧ HasFDerivAt (g a) (A a u) (G.coreCurve i u) := by
  apply StandardPosition.exists_frame_displacement _ (G.contDiff_coreCurve i) _ sm
  rintro x ⟨t,ht,rfl⟩
  cases i with
  | inl b =>
    let P := G.band b
    obtain ⟨s,W,nb,cs,eq⟩ := P.exists_ambient_coordinates
      (show G.coreCurve (.inl b) t ∈ P.support from ⟨(1/2,t),⟨by norm_num,ht⟩,rfl⟩)
    refine ⟨fun y ↦ (s y).2,W,nb,cs.snd,?_⟩
    intro u hu hin
    have he := eq (G.coreCurve (.inl b) u) hin (1/2,u) ⟨by norm_num,hu⟩ rfl
    dsimp only
    rw [he]
    exact ⟨rfl,fun _ ↦ rfl,fun a ↦ kill a u hu⟩
  | inr j =>
    let P := G.annulus j
    have periodic : Periodic (G.coreCurve (.inr j)) 1 := P.periodic _ (by norm_num)
    have dp : Periodic (deriv (G.coreCurve (.inr j))) 1 := fun u ↦
      (deriv_comp_add_const _ 1 u).symm.trans (congrArg (fun f ↦ deriv f u) (funext periodic))
    obtain ⟨s,W,nb,cs,eq⟩ := P.exists_ambient_coordinates
      (show G.coreCurve (.inr j) t ∈ P.support from ⟨(t,1/2),⟨ht,by norm_num⟩,rfl⟩)
    refine ⟨fun y ↦ (s y).1,W,nb,cs.fst,?_⟩
    intro u hu hin
    obtain ⟨n,hn⟩ := eq (G.coreCurve (.inr j) u) hin (u,1/2) ⟨hu,by norm_num⟩ rfl
    dsimp only
    rw [hn]
    exact ⟨periodic.zsmul n u,fun a ↦ (per j rfl a).zsmul n u,fun a ↦ (dp.zsmul n u).symm ▸ kill a u hu⟩

end Turaev94.RibbonGraphs.RibbonSurface
