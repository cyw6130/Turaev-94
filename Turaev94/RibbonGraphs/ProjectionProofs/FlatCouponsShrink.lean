/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsIsotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Shrinking coupons by a marked ambient isotopy

A cutoff extends a small change of a smooth coupon chart to an ambient isotopy
supported in that chart. Iterating a single contraction places the entire coupon
in an arbitrarily small neighborhood of its center, preserving both marked bases.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

/-- A small smooth variation of a chart on a compact set can be realized by an ambient
isotopy supported in its target, with pointwise agreement on the compact set. -/
theorem AmbientIsotopy.eventually_exists_eqOn_chart (e : OpenPartialHomeomorph Space Space)
    (he : ContDiffOn ℝ ∞ e.symm e.target) (hs : ∀ x ∈ e.target, x.2.2 ∈ Ioo (0 : ℝ) 1)
    {K : Set Space} (hk : IsCompact K) (hin : K ⊆ e.source) {f : ℝ → Space → Space}
    (smooth : ContDiff ℝ ∞ (uncurry f)) (h₀ : EqOn (f 0) e e.source) :
    ∀ᶠ a in 𝓝 0, ∃ I : AmbientIsotopy, (∀ x ∈ K, I.endpoint (e x) = f a x) ∧
      ∀ t x, x ∉ e.target → I.forward (t,x) = x := by
  have hc := hk.image_of_continuousOn (e.continuousOn.mono hin)
  obtain ⟨B, hB, hKB, hBt⟩ := exists_compact_between hc e.open_target
    (show e '' K ⊆ e.target by rintro _ ⟨x,hx,rfl⟩; exact e.map_source (hin hx))
  obtain ⟨β, hβ, _, supp, one⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    isOpen_interior hc.isClosed hKB
  let F a (x : Space) := x + β x • (f a (e.symm x) - x)
  have zero (x : Space) (hx : x ∉ B) : β x = 0 := by
    apply notMem_support.mp
    rw [supp]
    exact fun hi ↦ hx (interior_subset hi)
  have fix (a x) (hx : x ∉ B) : F a x = x := by simp [F,zero x hx]
  have sF : ContDiff ℝ ∞ (uncurry F) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases ht : p.2 ∈ e.target
    · have h := (he p.2 ht).contDiffAt (e.open_target.mem_nhds ht)
      exact contDiffAt_snd.add ((hβ.contDiffAt.comp p contDiffAt_snd).smul
        ((smooth.contDiffAt.comp p (contDiffAt_fst.prodMk (h.comp p contDiffAt_snd))).sub
          contDiffAt_snd))
    · have hx : p.2 ∉ B := fun h ↦ ht (hBt h)
      apply contDiffAt_snd.congr_of_eventuallyEq
      exact (continuous_snd.continuousAt.preimage_mem_nhds (hB.isClosed.isOpen_compl.mem_nhds hx)
        : Prod.snd ⁻¹' Bᶜ ∈ 𝓝 p) |> fun h ↦ mem_of_superset h (fun q hq ↦ fix q.1 q.2 hq)
  have idF : F 0 = id := by
    funext x
    by_cases ht : x ∈ e.target
    · simp [F,h₀ (e.map_target ht),e.right_inv ht]
    · exact fix _ _ (fun h ↦ ht (hBt h))
  filter_upwards [AmbientIsotopy.eventually_exists_of_compact_family sF hB
    (fun p hp ↦ hs p (hBt hp)) fix idF] with a ha
  obtain ⟨I, hI, hfix⟩ := ha
  refine ⟨I, fun x hx ↦ ?_, fun t x hx ↦ hfix t x (fun h ↦ hx (hBt h))⟩
  rw [hI]
  simp [F, (one (e x)).mp (mem_image_of_mem _ hx), e.left_inv (hin hx)]

namespace Coupon

private noncomputable def center : ℝ × ℝ := (1/2, 1/2)

private noncomputable def contract (r : ℝ) (p : ℝ × ℝ) := center + r • (p - center)

private theorem contract_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) : contract r p ∈ unitSquare := by
  have hc : center ∈ unitSquare := by norm_num [center,unitSquare]
  have eq : contract r p = (1-r) • center + r • p := by
    simp only [contract, sub_smul, one_smul, smul_sub]
    abel
  rw [eq]
  exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) hc hp
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

/-- An isotopy supported inside the given coupon chart places the entire marked coupon
inside any prescribed neighborhood of its center. Its endpoint on the coupon is an
explicit positive homothety in the original coupon coordinates. -/
theorem exists_ambientIsotopy_shrink (P : Coupon) (e : OpenPartialHomeomorph Space Space)
    (hin : ({0} ×ˢ unitSquare) ⊆ e.source)
    (he : ContDiff ℝ ∞ e) (hinv : ContDiffOn ℝ ∞ e.symm e.target)
    (hs : ∀ x ∈ e.target, x.2.2 ∈ Ioo (0 : ℝ) 1)
    (param : ∀ p, e (0,p) = P.param p) {U : Set Space} (hU : U ∈ 𝓝 (P.param (1/2,1/2))) :
    ∃ (I : AmbientIsotopy) (r : ℝ), r ∈ Ioc 0 1 ∧
      (∀ p ∈ unitSquare, I.endpoint (P.param p) = P.param ((1/2,1/2) + r • (p - (1/2,1/2)))) ∧
      I.endpoint '' P.support ⊆ U ∧ ∀ t x, x ∉ e.target → I.forward (t,x) = x := by
  let f (a : ℝ) (u : Space) := e (u.1, contract (1-a) u.2)
  have sm : ContDiff ℝ ∞ (uncurry f) := he.comp (contDiff_snd.fst.prodMk
    (contDiff_const.add ((contDiff_const.sub contDiff_fst).smul (contDiff_snd.snd.sub contDiff_const))))
  have start : EqOn (f 0) e e.source := fun x _ ↦ by simp [f,contract]
  have ev := AmbientIsotopy.eventually_exists_eqOn_chart e hinv hs
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)) hin sm start
  obtain ⟨a, ⟨⟨I, hI, outside⟩, ha₀⟩, ha₁⟩ :=
    (((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).and
      ((gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  let r := 1-a
  have hr : 0 < r := sub_pos.mpr ha₁
  have hr' : r < 1 := sub_lt_self _ ha₀
  have step (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
      I.endpoint (P.param p) = P.param (contract r p) :=
    (param p ▸ hI (0,p) ⟨rfl,hp⟩).trans (param _)
  have small : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ p ∈ unitSquare, P.param (contract b p) ∈ U := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro p _
    have cont : Continuous (fun x : ℝ × (ℝ × ℝ) ↦ P.param (contract x.1 x.2)) :=
      P.smooth.continuous.comp (continuous_const.add (continuous_fst.smul
        (continuous_snd.sub continuous_const)))
    apply cont.continuousAt.preimage_mem_nhds
    simpa [contract, center] using hU
  have evn : ∀ᶠ n : ℕ in atTop, ∀ p ∈ unitSquare, P.param (contract (r^n) p) ∈ U :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr') small
  obtain ⟨n,hn⟩ := evn.exists
  have iter (n : ℕ) : ∃ J : AmbientIsotopy,
      (∀ p ∈ unitSquare, J.endpoint (P.param p) = P.param (contract (r^n) p)) ∧
      ∀ t x, x ∉ e.target → J.forward (t,x) = x := by
    induction n with
    | zero =>
      exact ⟨.refl,fun p _ ↦ by simp [contract,AmbientIsotopy.endpoint,AmbientIsotopy.refl],
        fun _ _ _ ↦ rfl⟩
    | succ n ih =>
      obtain ⟨J,hJ,hout⟩ := ih
      refine ⟨J.trans I,fun p hp ↦ ?_,fun t x hx ↦ ?_⟩
      · change I.endpoint (J.endpoint (P.param p)) = _
        rw [hJ p hp,step _ (contract_mem ⟨pow_nonneg hr.le _,pow_le_one₀ hr.le hr'.le⟩ hp)]
        congr 1
        simp only [contract, add_sub_cancel_left, smul_smul, pow_succ']
      · change I.forward (t,J.forward (t,x)) = x
        rw [hout t x hx, outside t x hx]
  obtain ⟨J,hJ,hout⟩ := iter n
  refine ⟨J,r^n,⟨pow_pos hr _,pow_le_one₀ hr.le hr'.le⟩,hJ,?_,hout⟩
  rintro _ ⟨_, ⟨p,hp,rfl⟩, rfl⟩
  rw [hJ p hp]
  exact hn p hp

end Coupon

end Turaev94.RibbonGraphs
