/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Disjoint smooth coordinate neighborhoods of the coupons

The two chart tangents and their cross product give three ambient coordinates along a
coupon, up to and including its corners. Compactness extends local invertibility to
one injective chart around the whole closed parameter square. The coordinate
neighborhoods of different coupons can be chosen disjointly in the open slab.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Filter Set
open scoped ContDiff Topology

noncomputable section

/-- The cross product in the given right-handed ambient coordinates. -/
def Space.cross (a b : Space) : Space :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)

open Space in
private theorem volume_cross_pos (a b v : Space) (h : 0 < orientedVolume a b v) :
    0 < orientedVolume a b (cross a b) := by
  let n := cross a b
  have vol (w : Space) : orientedVolume a b w = n.1*w.1 + n.2.1*w.2.1 + n.2.2*w.2.2 := by
    dsimp [orientedVolume,n,cross]
    ring
  rw [vol] at h ⊢
  change 0 < n.1*n.1 + n.2.1*n.2.1 + n.2.2*n.2.2
  by_contra! hn
  have h₁ : n.1 = 0 := by nlinarith [sq_nonneg n.2.1, sq_nonneg n.2.2, sq_nonneg n.1]
  have h₂ : n.2.1 = 0 := by nlinarith [sq_nonneg n.2.1, sq_nonneg n.2.2, sq_nonneg n.1]
  have h₃ : n.2.2 = 0 := by nlinarith [sq_nonneg n.2.1, sq_nonneg n.2.2, sq_nonneg n.1]
  simp only [h₁,h₂,h₃,zero_mul,add_zero,lt_self_iff_false] at h

namespace SmoothPatch

open Space

/-- Coordinates with first variable the signed displacement along the chart normal.
The plane at first coordinate zero is the original parametrization. -/
def normalCoordinates (P : SmoothPatch) (w : Space) : Space :=
  let L := fderiv ℝ P.param w.2
  P.param w.2 + w.1 • Space.cross (L (1,0)) (L (0,1))

theorem normalCoordinates_zero (P : SmoothPatch) (p : ℝ × ℝ) :
    P.normalCoordinates (0,p) = P.param p := by simp only [normalCoordinates, zero_smul, add_zero]

private theorem contDiff_normal (P : SmoothPatch) : ContDiff ℝ ∞ (fun p ↦
    cross (fderiv ℝ P.param p (1,0)) (fderiv ℝ P.param p (0,1))) := by
  have L : ContDiff ℝ ∞ (fderiv ℝ P.param) := P.smooth.fderiv_right (by simp)
  have a := L.clm_apply (contDiff_const (c := ((1,0) : ℝ × ℝ)))
  have b := L.clm_apply (contDiff_const (c := ((0,1) : ℝ × ℝ)))
  exact ((a.snd.fst.mul b.snd.snd).sub (a.snd.snd.mul b.snd.fst)).prodMk
    (((a.snd.snd.mul b.fst).sub (a.fst.mul b.snd.snd)).prodMk
      ((a.fst.mul b.snd.fst).sub (a.snd.fst.mul b.fst)))

theorem contDiff_normalCoordinates (P : SmoothPatch) : ContDiff ℝ ∞ P.normalCoordinates :=
  (P.smooth.comp contDiff_snd).add (contDiff_fst.smul (P.contDiff_normal.comp contDiff_snd))

private theorem invertible_normalCoordinates (P : SmoothPatch) {p : ℝ × ℝ} (hp : p ∈ unitSquare)
    (v : Space) (hv : 0 < orientedVolume (fderiv ℝ P.param p (1,0))
      (fderiv ℝ P.param p (0,1)) v) : (fderiv ℝ P.normalCoordinates (0,p)).IsInvertible := by
  let L := fderiv ℝ P.param p
  let a := L (1,0)
  let b := L (0,1)
  let n := cross a b
  let F := fderiv ℝ P.normalCoordinates (0,p)
  have normal := (P.contDiff_normal.comp (contDiff_snd (E := ℝ))).differentiable (by decide) (0,p)
  have d := ((P.smooth.differentiable (by decide) p).hasFDerivAt.comp (f := Prod.snd)
    ((0 : ℝ),p) hasFDerivAt_snd).add (hasFDerivAt_fst.smul normal.hasFDerivAt)
  have jac (w : Space) : F w = L w.2 + w.1 • n := by
    have eq := DFunLike.congr_fun (show HasFDerivAt P.normalCoordinates _ (0,p) from d).fderiv w
    simp only [zero_smul, zero_add, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply] at eq
    exact eq
  have decomp (s : ℝ × ℝ) : L s = s.1 • a + s.2 • b := by
    rw [← map_smul, ← map_smul, ← map_add]
    apply congrArg L
    ext <;> simp
  have positive := volume_cross_pos a b v hv
  have kernel : F.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    change F w = 0 at hw
    have eq := (jac w).symm.trans hw
    have det : orientedVolume a b (L w.2 + w.1 • n) = w.1 * orientedVolume a b n := by
      rw [decomp]
      simp only [orientedVolume, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [eq, show orientedVolume a b 0 = 0 by simp [orientedVolume]] at det
    have hw₁ : w.1 = 0 := (mul_eq_zero.mp det.symm).resolve_right positive.ne'
    rw [hw₁, zero_smul, add_zero] at eq
    exact Prod.ext hw₁ (P.immersion p hp (eq.trans (map_zero _).symm))
  exact ⟨ContinuousLinearEquiv.ofBijective F kernel (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp kernel))), rfl⟩

end SmoothPatch

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem exists_disjoint_coupon_opens :
    ∃ U : Fin G.coupons → Set Space, (∀ q, IsOpen (U q) ∧ (G.coupon q).support ⊆ U q ∧
      ∀ p ∈ U q, p.2.2 ∈ Ioo (0 : ℝ) 1) ∧ Pairwise (fun q r ↦ Disjoint (U q) (U r)) := by
  let S q := (G.coupon q).support
  let slabInterior := {p : Space | p.2.2 ∈ Ioo (0 : ℝ) 1}
  let U q := slabInterior ∩ ⋂ r : {r : Fin G.coupons // r ≠ q},
    {p | Metric.infDist p (S q) < Metric.infDist p (S r.val)}
  refine ⟨U, fun q ↦ ⟨?_, ?_, fun _ h ↦ h.1⟩, ?_⟩
  · exact (isOpen_Ioo.preimage continuous_snd.snd).inter (isOpen_iInter_of_finite (fun r ↦
      isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)))
  · intro p hp
    refine ⟨G.coupon_interior q hp, mem_iInter.mpr (fun r ↦ ?_)⟩
    change Metric.infDist p (S q) < Metric.infDist p (S r.val)
    rw [Metric.infDist_zero_of_mem hp]
    apply (Metric.infDist_pos_iff_notMem_closure (s := S r.val) ⟨_, (0,0),
      by norm_num [unitSquare], rfl⟩).mp
    rw [(G.coupon r.val).isCompact_support.isClosed.closure_eq]
    exact disjoint_left.mp (G.disjoint_coupons r.property.symm) hp
  · intro q r ne
    apply disjoint_left.mpr
    intro p hq hr
    have h₁ := mem_iInter.mp hq.2 (⟨r,ne.symm⟩ : {r // r ≠ q})
    have h₂ := mem_iInter.mp hr.2 (⟨q,ne⟩ : {q // q ≠ r})
    exact lt_asymm (show Metric.infDist p (S q) < Metric.infDist p (S r) from h₁) h₂

private theorem exists_coupon_chart (q : Fin G.coupons) {U : Set Space}
    (ho : IsOpen U) (hu : (G.coupon q).support ⊆ U) :
    ∃ e : OpenPartialHomeomorph Space Space,
      ({0} ×ˢ unitSquare) ⊆ e.source ∧ e.target ⊆ U ∧
      (e : Space → Space) = (G.coupon q).normalCoordinates ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let P := G.coupon q
  let F := P.normalCoordinates
  let K := ({0} : Set ℝ) ×ˢ unitSquare
  let W := {x | (fderiv ℝ F x).IsInvertible}
  have smooth := P.contDiff_normalCoordinates
  have openW : IsOpen W := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (smooth.continuous_fderiv (by simp))
  obtain ⟨v, _, _, _, pos, _⟩ := G.orientation
  have good : K ⊆ W := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    obtain rfl : t = 0 := ht
    exact P.invertible_normalCoordinates hp _ (pos q p hp)
  have inj : InjOn F K := by
    rintro ⟨u,p⟩ ⟨hu,hp⟩ ⟨w,r⟩ ⟨hw,hr⟩ eq
    obtain rfl : u = 0 := hu
    obtain rfl : w = 0 := hw
    exact Prod.ext rfl (P.embedding hp hr ((P.normalCoordinates_zero p).symm.trans
      (eq.trans (P.normalCoordinates_zero r))))
  have regular {x : Space} (hx : x ∈ W) : ∃ E : Space ≃L[ℝ] Space,
      HasStrictFDerivAt F (E : Space →L[ℝ] Space) x := by
    obtain ⟨E,he⟩ := hx
    exact ⟨E, he.symm ▸ smooth.hasStrictFDerivAt (by decide)⟩
  obtain ⟨V, hV, hKV, hi⟩ := inj.exists_isOpen_superset
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc))
    (fun _ _ ↦ smooth.continuous.continuousAt) (fun x hx ↦ by
      obtain ⟨_, d⟩ := regular (good hx)
      exact ⟨_, (d.toOpenPartialHomeomorph F).open_source.mem_nhds
        d.mem_toOpenPartialHomeomorph_source, (d.toOpenPartialHomeomorph F).injOn⟩)
  let B := V ∩ W ∩ F ⁻¹' U
  have openB : IsOpen B := (hV.inter openW).inter (ho.preimage smooth.continuous)
  have hKB : K ⊆ B := by
    rintro ⟨t,p⟩ h
    refine ⟨⟨hKV h, good h⟩, hu ?_⟩
    obtain rfl : t = 0 := h.1
    exact ⟨p,h.2,(P.normalCoordinates_zero p).symm⟩
  have openMap : IsOpenMap (B.domRestrict F) := by
    apply IsOpenMap.of_nhds_le
    intro x
    obtain ⟨_, d⟩ := regular x.property.1.2
    change 𝓝 (F x.val) ≤ map (F ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr (openB.mem_nhds x.property),
      d.map_nhds_eq_of_equiv]
  let b := (hi.mono (show B ⊆ V from fun _ h ↦ h.1.1)).toPartialEquiv F B
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict b smooth.continuous.continuousOn openMap openB
  refine ⟨e, hKB, ?_, rfl, ?_⟩
  · rintro y ⟨x,hx,rfl⟩
    exact hx.2
  · intro y hy
    obtain ⟨_, d⟩ := regular (x := e.symm y) (e.map_target hy).1.2
    exact (e.contDiffAt_symm hy d.hasFDerivAt smooth.contDiffAt).contDiffWithinAt

/-- Simultaneous disjoint ambient charts flatten all coupon parametrizations in local
coordinates, preserving the marked bases and their parameter order. The targets lie
strictly inside the slab and include the entire coupon, including all four corners. -/
theorem exists_disjoint_coupon_charts_within {W : Set Space} (hW : IsOpen W)
    (hG : ∀ q, (G.coupon q).support ⊆ W) :
    ∃ e : Fin G.coupons → OpenPartialHomeomorph Space Space,
      (∀ q, ({0} ×ˢ unitSquare) ⊆ (e q).source ∧
        (∀ p ∈ (e q).target, p.2.2 ∈ Ioo (0 : ℝ) 1) ∧
        (∀ p, e q (0,p) = (G.coupon q).param p) ∧
        ContDiff ℝ ∞ (e q) ∧ ContDiffOn ℝ ∞ (e q).symm (e q).target ∧ (e q).target ⊆ W) ∧
      Pairwise (fun q r ↦ Disjoint (e q).target (e r).target) := by
  obtain ⟨U, hU, hd⟩ := G.exists_disjoint_coupon_opens
  choose e hs ht he hinv using fun q ↦
    G.exists_coupon_chart q ((hU q).1.inter hW) (subset_inter (hU q).2.1 (hG q))
  exact ⟨e, fun q ↦ ⟨hs q, fun p hp ↦ (hU q).2.2 p (ht q hp).1, fun p ↦
    (congrFun (he q) (0,p)).trans ((G.coupon q).normalCoordinates_zero p),
    (he q).symm ▸ (G.coupon q).contDiff_normalCoordinates, hinv q, fun _ h ↦ (ht q h).2⟩,
    fun q r h ↦ (hd h).mono (fun _ hx ↦ (ht q hx).1) (fun _ hx ↦ (ht r hx).1)⟩

/-- Simultaneous disjoint ambient charts flatten all coupon parametrizations in local
coordinates, preserving the marked bases and their parameter order. The targets lie
strictly inside the slab and include the entire coupon, including all four corners. -/
theorem exists_disjoint_coupon_charts :
    ∃ e : Fin G.coupons → OpenPartialHomeomorph Space Space,
      (∀ q, ({0} ×ˢ unitSquare) ⊆ (e q).source ∧
        (∀ p ∈ (e q).target, p.2.2 ∈ Ioo (0 : ℝ) 1) ∧
        (∀ p, e q (0,p) = (G.coupon q).param p) ∧
        ContDiff ℝ ∞ (e q) ∧ ContDiffOn ℝ ∞ (e q).symm (e q).target) ∧
      Pairwise (fun q r ↦ Disjoint (e q).target (e r).target) := by
  obtain ⟨e,he,hd⟩ := G.exists_disjoint_coupon_charts_within isOpen_univ
    (fun _ ↦ subset_univ _)
  exact ⟨e, fun q ↦ ⟨(he q).1, (he q).2.1, (he q).2.2.1, (he q).2.2.2.1,
    (he q).2.2.2.2.1⟩, hd⟩

end RibbonSurface

end

end Turaev94.RibbonGraphs
