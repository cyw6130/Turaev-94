/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardStability
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Width contractions with fixed core and marked ends

Contracting transversely to the middle line multiplies the picture Jacobian
by the width factor. For a band this factor can vary along the core and stay
one at both ends. Its longitudinal derivative makes no contribution to the
determinant. Annuli use the radial coordinate and retain the full angular seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

/-- Positive affine contraction of a transverse coordinate about the core. -/
def coreWidth (r u : ℝ) := 1/2 + r * (u-1/2)

theorem coreWidth_mem {r u : ℝ} (hr : r ∈ Icc 0 1) (hu : u ∈ Icc 0 1) : coreWidth r u ∈ Icc 0 1 := by
  have h := convex_Icc (0 : ℝ) 1 (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num) hu
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  convert h using 1
  simp only [coreWidth,smul_eq_mul]
  ring

private theorem coreWidth_eventually {U : Set ℝ} (hU : U ∈ 𝓝 (1/2 : ℝ)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, coreWidth r u ∈ U := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u _
  have hc : Continuous (fun p : ℝ × ℝ ↦ coreWidth p.1 p.2) :=
    continuous_const.add (continuous_fst.mul (continuous_snd.sub continuous_const))
  exact hc.continuousAt.preimage_mem_nhds (by simpa [coreWidth] using hU)

/-- Width contraction of a band. The two bases are fixed when the factor is
one near the corresponding longitudinal parameters. -/
def bandWidthMap (r : ℝ → ℝ) (p : ℝ × ℝ) := (coreWidth (r p.2) p.1,p.2)

/-- Radial contraction of an annular parameter square. -/
def annulusWidthMap (r : ℝ) (p : ℝ × ℝ) := (p.1,coreWidth r p.2)

private theorem jacobian_comp_axes (P : SmoothPatch) {g : (ℝ × ℝ) → ℝ × ℝ} {p : ℝ × ℝ}
    {L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} (dg : HasFDerivAt g L p) :
    projectedJacobian (P.param ∘ g) p = pictureArea (L (1,0)) (L (0,1)) * projectedJacobian P.param (g p) := by
  let A := fderiv ℝ P.param (g p)
  have expand (w : ℝ × ℝ) : A w = w.1 • A (1,0) + w.2 • A (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    apply congrArg A
    ext <;> simp
  have d := (P.smooth.differentiable (by decide) (g p)).hasFDerivAt.comp p dg
  unfold projectedJacobian
  rw [d.fderiv]
  change pictureArea (picture (A (L (1,0)))) (picture (A (L (0,1)))) = _
  rw [expand (L (1,0)),expand (L (0,1))]
  simp only [pictureArea,picture,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  dsimp only [A]
  ring

theorem projectedJacobian_bandWidthMap (P : SmoothPatch) {r : ℝ → ℝ} (hr : Differentiable ℝ r) (p : ℝ × ℝ) :
    projectedJacobian (P.param ∘ bandWidthMap r) p = r p.2 * projectedJacobian P.param (bandWidthMap r p) := by
  let w := (hr p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ))
  have row := (hasFDerivAt_const (1/2 : ℝ) p).add (w.mul (hasFDerivAt_fst.sub (hasFDerivAt_const (1/2 : ℝ) p)))
  rw [jacobian_comp_axes P (g := bandWidthMap r) (row.prodMk hasFDerivAt_snd)]
  simp [pictureArea]

theorem projectedJacobian_annulusWidthMap (P : SmoothPatch) (r : ℝ) (p : ℝ × ℝ) :
    projectedJacobian (P.param ∘ annulusWidthMap r) p = r * projectedJacobian P.param (annulusWidthMap r p) := by
  have row := (hasFDerivAt_const (1/2 : ℝ) p).add
    ((hasFDerivAt_const r p).mul ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub (hasFDerivAt_const (1/2 : ℝ) p)))
  rw [jacobian_comp_axes P (g := annulusWidthMap r) (hasFDerivAt_fst.prodMk row)]
  simp [pictureArea]

/-- A band positive on its core and on strips at both ends admits a smooth
positive width profile fixing those ends and giving positivity on the full square. -/
theorem SmoothPatch.exists_blackboard_band_width (P : SmoothPatch)
    (core : ∀ t ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian P.param (1/2,t))
    (ends : ∀ e : Base, ∀ᶠ t in 𝓝 e.coordinate, ∀ u ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian P.param (u,t)) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ t, r t ∈ Ioc 0 1) ∧
      (∀ e : Base, r =ᶠ[𝓝 e.coordinate] fun _ ↦ 1) ∧
      ∀ p ∈ unitSquare, 0 < projectedJacobian (P.param ∘ bandWidthMap r) p := by
  let good := {t | ∀ u ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian P.param (u,t)}
  let bad := Icc (0 : ℝ) 1 ∩ (interior good)ᶜ
  have small := coreWidth_eventually (P.eventually_band_jacobian_pos core)
  obtain ⟨ε,⟨hε,pos⟩,lt⟩ := (((small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).and ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).exists
  have closed : IsClosed bad := isClosed_Icc.inter isOpen_interior.isClosed_compl
  have avoid : bad ⊆ (Ioo (0 : ℝ) 1) := by
    intro t ht
    have ne (e : Base) : t ≠ e.coordinate := fun eq ↦ ht.2 (eq ▸ mem_interior_iff_mem_nhds.mpr (ends e))
    exact ⟨ht.1.1.lt_of_ne (ne .bottom).symm,ht.1.2.lt_of_ne (ne .top)⟩
  obtain ⟨L,hL,mem,sub⟩ := exists_compact_between (isCompact_Icc.inter_right isOpen_interior.isClosed_compl)
    isOpen_Ioo avoid
  obtain ⟨b,hb,bound,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_interior closed mem
  let r t := 1 - (1-ε)*b t
  have bd (t) : r t ∈ Ioc 0 1 := by
    have h := bound (mem_range_self t)
    exact ⟨sub_pos.mpr (((mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr lt.le))).trans_lt
      (by simpa using sub_lt_self 1 pos)),sub_le_self _ (mul_nonneg (sub_nonneg.mpr lt.le) h.1)⟩
  refine ⟨r,contDiff_const.sub (contDiff_const.mul hb),bd,?_,?_⟩
  · intro e
    have out : e.coordinate ∉ L := fun h ↦ by cases e <;> simpa [Base.coordinate] using sub h
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds out] with t ht
    have zero : b t = 0 := notMem_support.mp (supp ▸ fun h ↦ ht (interior_subset h))
    simp only [r,zero,mul_zero,sub_zero]
  · rintro ⟨u,t⟩ ⟨hu,ht⟩
    rw [projectedJacobian_bandWidthMap P ((contDiff_const.sub (contDiff_const.mul hb)).differentiable (by decide))]
    apply mul_pos (bd t).1
    by_cases h : t ∈ interior good
    · exact interior_subset h _ (coreWidth_mem ⟨(bd t).1.le,(bd t).2⟩ hu)
    · have eq : r t = ε := by dsimp only [r]; rw [(one t).mp ⟨ht,h⟩,mul_one]; ring
      change 0 < projectedJacobian P.param (coreWidth (r t) u,t)
      rw [eq]
      exact hε u hu t ht

/-- A constant radial contraction suffices for an annulus, uniformly across
the periodic seam. -/
theorem SmoothPatch.exists_blackboard_annulus_width (P : SmoothPatch)
    (core : ∀ t ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian P.param (t,1/2)) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ p ∈ unitSquare, 0 < projectedJacobian (P.param ∘ annulusWidthMap r) p := by
  have small := coreWidth_eventually (P.eventually_annulus_jacobian_pos core)
  obtain ⟨r,⟨hr,pos⟩,lt⟩ := (((small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).and ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,⟨pos,lt.le⟩,fun p hp ↦ (projectedJacobian_annulusWidthMap P r p) ▸ mul_pos pos (hr p.2 hp.2 p.1 hp.1)⟩

end

end Turaev94.RibbonGraphs
