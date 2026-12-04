/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Regular local equations of an embedded annulus

A linear left inverse to the chart differential gives two local coordinates.
The remaining coordinate is a smooth function of these. Periodicity and
compactness isolate the sheet even at the seam and the radial boundary.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Annulus

open Set Function Topology Filter
open scoped ContDiff

private abbrev Plane := ℝ × ℝ

private theorem exists_smooth_local_graph (A : Annulus) (u : Plane)
    (q : Space →L[ℝ] Plane) (height : Space →L[ℝ] ℝ)
    (hinv : (fderiv ℝ (q ∘ A.param) u).IsInvertible) :
    ∃ (V : Set Plane) (f : Plane → ℝ), IsOpen V ∧ u ∈ V ∧ ContDiff ℝ ∞ f ∧
      ∀ v ∈ V, height (A.param v) = f (q (A.param v)) := by
  let g := q ∘ A.param
  have hg : ContDiff ℝ ∞ g := q.contDiff.comp A.smooth
  have hd := (hg.differentiable (by simp) u).hasFDerivAt
  obtain ⟨e,he⟩ := hinv
  rw [← he] at hd
  let H := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
  have huH : u ∈ H.source := hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  have invOpen : IsOpen {v | (fderiv ℝ g v).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (hg.continuous_fderiv (by simp))
  let V₀ := H.source ∩ {v | (fderiv ℝ g v).IsInvertible}
  have hopen : IsOpen V₀ := H.open_source.inter invOpen
  have hu₀ : u ∈ V₀ := ⟨huH,⟨e,he⟩⟩
  let W := H.symm ⁻¹' V₀ ∩ H.target
  have hW : IsOpen W := by
    rw [show W = H.symm.source ∩ H.symm ⁻¹' V₀ from Set.inter_comm ..]
    exact H.symm.continuousOn.isOpen_inter_preimage H.open_target hopen
  have hw : g u ∈ W := by
    refine ⟨?_, H.map_source huH⟩
    change H.symm (H u) ∈ V₀
    rwa [H.left_inv huH]
  obtain ⟨b,hsupp,_,hb,_,hb₁⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hW.mem_nhds hw)
  let bump (p : Plane) := Real.smoothTransition (2 * b p)
  have bdiff : ContDiff ℝ ∞ bump := Real.smoothTransition.contDiff.comp (contDiff_const.mul hb)
  let value (p : Plane) := height (A.param (H.symm p))
  let f (p : Plane) := bump p * value p
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun p ↦ by
    by_cases hp : p ∈ W
    · obtain ⟨e',he'⟩ := hp.1.2
      have dd := (hg.differentiable (by simp) (H.symm p)).hasFDerivAt
      rw [← he'] at dd
      have hh : ContDiffAt ℝ ∞ H.symm p := H.contDiffAt_symm hp.2 dd hg.contDiffAt
      exact bdiff.contDiffAt.mul ((height.contDiff.comp A.smooth).contDiffAt.comp p hh)
    · have hb₀ := notMem_tsupport_iff_eventuallyEq.mp (fun hx ↦ hp (hsupp hx))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hb₀] with q hq
      change b q = 0 at hq
      simp [f,bump,hq, Real.smoothTransition.zero_of_nonpos]
  let V := H.source ∩ {v | 1/2 < b (g v)}
  have hv : IsOpen V := H.open_source.inter (isOpen_lt continuous_const (hb.continuous.comp hg.continuous))
  refine ⟨V, f, hv, ⟨huH, ?_⟩, hf, ?_⟩
  · change 1/2 < b (g u)
    rw [hb₁]
    norm_num
  · intro v hv
    have ho : 1 ≤ 2 * b (g v) := by linarith [show 1/2 < b (g v) from hv.2]
    change height (A.param v) = Real.smoothTransition (2 * b (g v)) * height (A.param (H.symm (H v)))
    rw [Real.smoothTransition.one_of_one_le ho, one_mul, H.left_inv hv.1]

private theorem exists_shift_of_param_eq (A : Annulus) {u v : Plane} (hu : u ∈ unitSquare)
    (hv : v ∈ unitSquare) (he : A.param u = A.param v) :
    ∃ k : ℤ, (u.1 + k • (1 : ℝ), u.2) = v := by
  let red (x : Plane) := (toIcoMod zero_lt_one 0 x.1,x.2)
  have mem (x : Plane) (hx : x ∈ unitSquare) : red x ∈ Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨toIcoMod_mem_Ico' _ _,hx.2⟩
  have eq (x : Plane) (hx : x ∈ unitSquare) : A.param (red x) = A.param x :=
    (A.periodic _ hx.2).sub_zsmul_eq _
  have h := A.embedding (mem u hu) (mem v hv) ((eq u hu).trans (he.trans (eq v hv).symm))
  obtain ⟨k,hk⟩ := (toIcoMod_eq_toIcoMod zero_lt_one (a := (0 : ℝ)) (b := u.1) (c := v.1)).mp (congrArg Prod.fst h)
  have h₂ := congrArg Prod.snd h
  change u.2 = v.2 at h₂
  exact ⟨k, Prod.ext (by linarith only [hk]) h₂⟩

/-- The chart differential agrees at the two representatives of a seam point. -/
theorem fderiv_eq_of_param_eq (A : Annulus) {u v : ℝ × ℝ} (hu : u ∈ unitSquare)
    (hv : v ∈ unitSquare) (he : A.param u = A.param v) :
    fderiv ℝ A.param u = fderiv ℝ A.param v := by
  obtain ⟨k,hk⟩ := A.exists_shift_of_param_eq hu hv he
  let z : ℝ × ℝ := (k • (1 : ℝ),0)
  let S := (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1
  have shifted : EqOn (fun x ↦ A.param (x + z)) A.param S := by
    rintro ⟨s,t⟩ hx
    change A.param (s + k • 1,t + 0) = _
    rw [add_zero]
    exact (A.periodic t hx.2).zsmul k s
  have unique : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have mem : u ∈ S := ⟨trivial,hu.2⟩
  have eq := fderivWithin_congr' (𝕜 := ℝ) shifted mem
  have diff : DifferentiableAt ℝ (fun x ↦ A.param (x + z)) u :=
    (A.smooth.differentiable (by simp) _).comp u (differentiableAt_id.add_const z)
  rw [fderivWithin_eq_fderiv (unique _ mem) diff,fderivWithin_eq_fderiv (unique _ mem)
    (A.smooth.differentiable (by simp) _),fderiv_comp_add_right] at eq
  have e : u + z = v := by
    rw [← hk]
    exact Prod.ext rfl (add_zero _)
  rwa [e,eq_comm] at eq

/-- Every point of an embedded annulus has a smooth regular defining
function for its local sheet, including points at the angular seam or radial boundary. -/
theorem exists_regular_level (A : Annulus)
    {p : Space} (hp : p ∈ A.support) :
    ∃ (U : Set Space) (g : Space → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ A.support, g x = 0 := by
  obtain ⟨u,hu,rfl⟩ := hp
  let L := fderiv ℝ A.param u
  obtain ⟨π,hπ⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (A.immersion u hu))
  let q := π.toContinuousLinearMap
  have hinv : fderiv ℝ (q ∘ A.param) u = ContinuousLinearMap.id ℝ Plane := by
    rw [fderiv_comp u q.differentiableAt (A.smooth.differentiable (by simp) u)]
    rw [q.fderiv]
    exact ContinuousLinearMap.ext (LinearMap.congr_fun hπ)
  have ker : ¬ Function.Injective π := by
    intro inj
    have dim := π.finrank_le_finrank_of_injective inj
    norm_num [Module.finrank_prod] at dim
  obtain ⟨a,b,hab,ne⟩ := Function.not_injective_iff.mp ker
  let n := a - b
  have hn : n ≠ 0 := sub_ne_zero.mpr ne
  have hq : q n = 0 := by change π (a - b) = 0; rw [map_sub,hab,sub_self]
  obtain ⟨height,_,hnorm⟩ := exists_dual_vector ℝ n (norm_ne_zero_iff.mpr hn)
  obtain ⟨V,f,ho,huV,hf,depth⟩ := exists_smooth_local_graph A u q height
    (hinv ▸ ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩)
  let shift (k : ℤ) (v : Plane) := (v.1 + k • (1 : ℝ),v.2)
  let W := ⋃ k : ℤ, shift k ⁻¹' V
  have hW : IsOpen W := isOpen_iUnion fun k ↦ ho.preimage (by unfold shift; fun_prop)
  have closed : IsClosed (A.param '' (unitSquare \ W)) :=
    (((isCompact_Icc.prod isCompact_Icc).diff hW).image A.smooth.continuous).isClosed
  let g (x : Space) := height x - f (q x)
  have deriv_g (p : Space) : fderiv ℝ g p n = ‖n‖ := by
    have dd := height.hasFDerivAt.sub (((hf.differentiable (by simp) _).hasFDerivAt).comp p q.hasFDerivAt)
    rw [show fderiv ℝ g p = _ from dd.fderiv]
    change height n - fderiv ℝ f (q p) (q n) = _
    rw [hq,map_zero,sub_zero,hnorm]
    rfl
  refine ⟨_,g,closed.isOpen_compl, ?_, height.contDiff.sub (hf.comp q.contDiff), ?_, ?_⟩
  · rintro ⟨v,hv,he⟩
    obtain ⟨k,hk⟩ := exists_shift_of_param_eq A hv.1 hu he
    have heq : shift k v = u := hk
    apply hv.2 (mem_iUnion.mpr ⟨k, ?_⟩)
    change shift k v ∈ V
    rwa [heq]
  · intro he
    have hd := deriv_g (A.param u)
    rw [he] at hd
    exact (norm_ne_zero_iff.mpr hn) hd.symm
  · rintro _ ⟨hx,⟨v,hv,rfl⟩⟩
    have hvW : v ∈ W := by
      by_contra h
      exact hx ⟨v,⟨hv,h⟩,rfl⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hvW
    have he : A.param (shift k v) = A.param v := (A.periodic _ hv.2).zsmul k _
    exact sub_eq_zero.mpr (he ▸ depth (shift k v) hk)

/-- Local equation specialized to the blackboard charts used for standard projections. -/
theorem exists_regular_level_of_isBlackboard (A : Annulus) (_hbb : A.IsBlackboard)
    {p : Space} (hp : p ∈ A.support) :
    ∃ (U : Set Space) (g : Space → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ A.support, g x = 0 :=
  A.exists_regular_level hp

end Turaev94.RibbonGraphs.Annulus
