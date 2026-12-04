/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Ambient coordinates for width changes on embedded pieces

A linear left inverse to the chart differential supplies two coordinates
with invertible differential on the patch. Compactness excludes distant
parameter branches. At an annular seam the coordinate agrees with each
incoming angular parameter up to a whole turn.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

private theorem local_coordinates (P : SmoothPatch) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    ∃ (s : Space → ℝ × ℝ) (W : Set Space), W ∈ 𝓝 (P.param p) ∧ ContDiffOn ℝ ∞ s W ∧
      ∀ᶠ u in 𝓝 p, s (P.param u) = u := by
  let L := fderiv ℝ P.param p
  obtain ⟨B,left⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (P.immersion p hp))
  let A := B.toContinuousLinearMap
  let f := A ∘ P.param
  have smooth : ContDiff ℝ ∞ f := A.contDiff.comp P.smooth
  have d := A.hasFDerivAt.comp p (P.smooth.differentiable (by decide) p).hasFDerivAt
  have idL : A.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ContinuousLinearMap.ext fun u ↦ DFunLike.congr_fun left u
  have df : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toContinuousLinearMap p := by
    change HasFDerivAt f (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p
    exact idL ▸ d
  have ds := smooth.contDiffAt.hasStrictFDerivAt df (by decide)
  let e := ds.toOpenPartialHomeomorph f
  let V := {u | (fderiv ℝ f u).IsInvertible}
  have ov : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (smooth.continuous_fderiv (by simp))
  have inV : p ∈ V := ⟨ContinuousLinearEquiv.refl ..,df.fderiv.symm⟩
  let W := e.target ∩ e.symm ⁻¹' V
  have hn := ds.image_mem_toOpenPartialHomeomorph_target
  have back : e.symm (f p) = p := e.left_inv ds.mem_toOpenPartialHomeomorph_source
  have nb : W ∈ 𝓝 (f p) := inter_mem (e.open_target.mem_nhds hn)
    ((e.continuousAt_symm hn).preimage_mem_nhds (ov.mem_nhds (back.symm ▸ inV)))
  refine ⟨e.symm ∘ A,A ⁻¹' W,A.continuous.continuousAt.preimage_mem_nhds nb,?_,?_⟩
  · intro x hx
    obtain ⟨T,hT⟩ := hx.2
    exact ((e.contDiffAt_symm hx.1 (hT.symm ▸ (smooth.differentiable (by decide) _).hasFDerivAt)
      smooth.contDiffAt).comp x A.contDiff.contDiffAt).contDiffWithinAt
  · exact ds.eventually_left_inverse

/-- Ambient smooth coordinates recover the actual parameters of every nearby
point of a rectangular patch, including boundary points and corners. -/
theorem Rectangle.exists_ambient_coordinates (P : Rectangle) {x : Space} (hx : x ∈ P.support) :
    ∃ (s : Space → ℝ × ℝ) (W : Set Space), W ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ s W ∧
      ∀ y ∈ W, ∀ u ∈ unitSquare, P.param u = y → s y = u := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨s,W,hW,sm,inv⟩ := local_coordinates P.toSmoothPatch hp
  have near : ∀ᶠ y in 𝓝 (P.param p), ∀ u ∈ unitSquare, P.param u = y → s y = u := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro q hq
    by_cases eq : P.param q = P.param p
    · obtain rfl := P.embedding hq hp eq
      filter_upwards [continuous_snd.continuousAt.eventually inv] with w hw he
      exact he ▸ hw
    · filter_upwards [(isOpen_ne_fun (P.smooth.continuous.comp continuous_snd) continuous_fst).mem_nhds eq]
        with w hw he
      exact (hw he).elim
  exact ⟨s,_,inter_mem hW near,sm.mono inter_subset_left,fun _ h ↦ h.2⟩

private theorem angle_shift (A : Annulus) {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (eq : A.param q = A.param p) : ∃ n : ℤ, (q.1 + n • (1 : ℝ), q.2) = p := by
  let wrap (u : ℝ × ℝ) := (toIcoMod zero_lt_one 0 u.1,u.2)
  have wrapped {u : ℝ × ℝ} (hu : u ∈ unitSquare) : A.param (wrap u) = A.param u :=
    (A.periodic _ hu.2).sub_zsmul_eq _
  have lift {u : ℝ × ℝ} (hu : u ∈ unitSquare) : wrap u ∈ Ico (0 : ℝ) 1 ×ˢ Icc 0 1 :=
    ⟨toIcoMod_mem_Ico' zero_lt_one _,hu.2⟩
  have same := A.embedding (lift hq) (lift hp) ((wrapped hq).trans (eq.trans (wrapped hp).symm))
  let div := toIcoDiv (show (0 : ℝ) < 1 from zero_lt_one) 0
  refine ⟨div p.1-div q.1,Prod.ext ?_ (show q.2 = p.2 from Prod.mk.inj same |>.2)⟩
  have h := congrArg Prod.fst same
  change q.1 - div q.1 • (1 : ℝ) = p.1 - div p.1 • (1 : ℝ) at h
  rw [sub_smul]
  linarith only [h]

/-- A local angular coordinate covers both sides of an annular seam. On
the entire nearby portion of the annulus it recovers the radial coordinate
exactly and the angular coordinate up to an integer translation. -/
theorem Annulus.exists_ambient_coordinates (A : Annulus) {x : Space} (hx : x ∈ A.support) :
    ∃ (s : Space → ℝ × ℝ) (W : Set Space), W ∈ 𝓝 x ∧ ContDiffOn ℝ ∞ s W ∧
      ∀ y ∈ W, ∀ u ∈ unitSquare, A.param u = y →
        ∃ n : ℤ, s y = (u.1 + n • (1 : ℝ),u.2) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨s,W,hW,sm,inv⟩ := local_coordinates A.toSmoothPatch hp
  suffices near : ∀ᶠ y in 𝓝 (A.param p), ∀ u ∈ unitSquare, u ∈ unitSquare → A.param u = y →
      ∃ n : ℤ, s y = (u.1+n • (1 : ℝ),u.2) from
    ⟨s,_,inter_mem hW near,sm.mono inter_subset_left,fun y h u hu ↦ h.2 u hu hu⟩
  apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
  intro q hq
  by_cases eq : A.param q = A.param p
  · obtain ⟨n,hn⟩ := angle_shift A hp hq eq
    let shift (u : ℝ × ℝ) := (u.1+n • (1 : ℝ),u.2)
    have hc : Continuous (fun w : Space × (ℝ × ℝ) ↦ shift w.2) :=
      (continuous_snd.fst.add continuous_const).prodMk continuous_snd.snd
    have nb : ∀ᶠ w : Space × (ℝ × ℝ) in 𝓝 (A.param p,q), s (A.param (shift w.2)) = shift w.2 :=
      hc.continuousAt (x := (A.param p,q)) |>.eventually (p := fun v ↦ s (A.param v) = v) (show ∀ᶠ v in 𝓝 (shift q), s (A.param v) = v from (show shift q = p from hn).symm ▸ inv)
    filter_upwards [nb] with w hw hu he
    exact ⟨n,he ▸ ((congrArg s ((A.periodic _ hu.2).zsmul n w.2.1)).symm.trans hw)⟩
  · filter_upwards [(isOpen_ne_fun (A.smooth.continuous.comp continuous_snd) continuous_fst).mem_nhds eq]
      with w hw _ he
    exact (hw he).elim

end Turaev94.RibbonGraphs
