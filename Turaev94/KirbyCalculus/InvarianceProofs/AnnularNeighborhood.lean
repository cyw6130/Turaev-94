/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Thin embedded ribbons around a regular periodic strip

A smooth strip immersed along an embedded periodic core is embedded on a
uniformly thin annulus. The angular cut needs two-sided local injectivity at
its seam. Passing to the circle before applying compactness handles this seam.
The annulus can be chosen inside any prescribed open neighborhood of the core.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Function Topology Filter
open scoped ContDiff

private theorem exists_open_injOn_of_fderiv_injective {f : ℝ × ℝ → Space}
    (hf : ContDiff ℝ ∞ f) (x : ℝ × ℝ) (hx : Injective (fderiv ℝ f x)) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn f V := by
  let L := fderiv ℝ f x
  obtain ⟨g,hg⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hx)
  let G := g.toContinuousLinearMap
  have hGF : G.comp L = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    exact LinearMap.congr_fun hg
  have hstrict := G.hasStrictFDerivAt.comp x (hf.contDiffAt.hasStrictFDerivAt_fderiv (by simp))
  change HasStrictFDerivAt (G ∘ f) (G.comp L) x at hstrict
  rw [hGF] at hstrict
  let e := hstrict.toOpenPartialHomeomorph (f' := ContinuousLinearEquiv.refl ℝ _) (G ∘ f)
  exact ⟨e.source, e.open_source, hstrict.mem_toOpenPartialHomeomorph_source,
    fun _ ha _ hb hab ↦ e.injOn ha hb (congrArg G hab)⟩

private abbrev Turns := AddCircle (1 : ℝ)

private theorem exists_injective_periodic_strip (f : ℝ × ℝ → Space)
    (hf : ContDiff ℝ ∞ f) (period : ∀ y, Periodic (fun t ↦ f (t,y)) 1)
    (core : InjOn (fun t ↦ f (t,0)) (Ico 0 1))
    (regular : ∀ t, Injective (fderiv ℝ f (t,0))) :
    ∃ δ > (0 : ℝ), InjOn f (Ico 0 1 ×ˢ Ioo (-δ) δ) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let π : ℝ × ℝ → Turns × ℝ := Prod.map (↑) id
  let strip (p : Turns × ℝ) := (period p.2).lift p.1
  have hcomp (x : ℝ × ℝ) : strip (π x) = f x := (period x.2).lift_coe _
  have hπ := (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap.prodMap (IsOpenMap.id (X := ℝ))
  have surj : Surjective π := fun ⟨t,y⟩ ↦ by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective t
    exact ⟨(z,y), rfl⟩
  have hc : Continuous strip := by
    apply (hπ.isQuotientMap ((AddCircle.continuous_mk' _).prodMap continuous_id) surj).continuous_iff.mpr
    change Continuous (fun x ↦ strip (π x))
    rw [funext hcomp]
    exact hf.continuous
  let axis : Set (Turns × ℝ) := univ ×ˢ {0}
  have hi : InjOn strip axis := by
    rintro ⟨t,y⟩ hy ⟨s,z⟩ hz he
    obtain rfl : y = 0 := hy.2
    obtain rfl : z = 0 := hz.2
    let rep := AddCircle.equivIco (1 : ℝ) 0
    have ht (a : Turns) : (↑(rep a).val : Turns) = a := AddCircle.coe_equivIco
    have hm (a : Turns) : (rep a).val ∈ Ico (0 : ℝ) 1 := by simpa using (rep a).property
    refine Prod.ext ?_ rfl
    change t = s
    rw [← ht t, ← ht s] at he ⊢
    exact congrArg ((↑) : ℝ → Turns) (core (hm _) (hm _) he)
  have loc (p : Turns × ℝ) (hp : p ∈ axis) : ∃ V ∈ 𝓝 p, InjOn strip V := by
    obtain ⟨⟨x,y⟩,rfl⟩ := surj p
    obtain rfl : y = 0 := hp.2
    obtain ⟨U,ho,hu,hinj⟩ := exists_open_injOn_of_fderiv_injective hf (x,0) (regular x)
    refine ⟨π '' U, (hπ U ho).mem_nhds (mem_image_of_mem _ hu), ?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    exact congrArg π (hinj hu hv ((hcomp u).symm.trans (he.trans (hcomp v))))
  obtain ⟨V,ho,haxis,hinj⟩ := hi.exists_isOpen_superset (isCompact_univ.prod isCompact_singleton)
    (fun _ _ ↦ hc.continuousAt) loc
  obtain ⟨_,W,_,hw,hU,hW,hVW⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho haxis
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton 0)))
  have memV (p : ℝ × ℝ) (hp : p ∈ Ico 0 1 ×ˢ Ioo (-δ) δ) : π p ∈ V :=
    hVW ⟨hU (mem_univ _), hd (show p.2 ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hp.2)⟩
  refine ⟨δ,hδ,fun p hp q hq he ↦ ?_⟩
  have heq := hinj (memV p hp) (memV q hq) ((hcomp p).trans (he.trans (hcomp q).symm))
  have ht : (↑p.1 : Turns) = ↑q.1 := congrArg Prod.fst heq
  have hrep := congrArg (AddCircle.equivIco (1 : ℝ) 0) ht
  rw [AddCircle.equivIco_coe_eq (by simpa using hp.1),
    AddCircle.equivIco_coe_eq (by simpa using hq.1)] at hrep
  have hy := congrArg (@Prod.snd Turns ℝ) heq
  exact Prod.ext (congrArg Subtype.val hrep) hy

/-- A periodic strip regular along its embedded core restricts to an embedded annulus
inside the specified neighborhood and within the given open set of parameters.
The middle radial coordinate is the original core. -/
theorem exists_annulus_of_periodic_strip (f : ℝ × ℝ → Space) (hf : ContDiff ℝ ∞ f)
    (period : ∀ y, Periodic (fun t ↦ f (t,y)) 1)
    (core : InjOn (fun t ↦ f (t,0)) (Ico 0 1))
    (regular : ∀ t, Injective (fderiv ℝ f (t,0)))
    (U : Set Space) (ho : IsOpen U) (hu : ∀ t, f (t,0) ∈ U)
    (W : Set (ℝ × ℝ)) (hw : IsOpen W) (hwcore : ∀ t, (t,0) ∈ W) :
    ∃ (A : Annulus) (ε : ℝ), 0 < ε ∧ A.increasing = true ∧
      (∀ p, A.param p = f (p.1, ε * (p.2 - 1/2))) ∧ A.support ⊆ U ∧
      ∀ p ∈ unitSquare, (p.1, ε * (p.2 - 1/2)) ∈ W := by
  obtain ⟨δ,hδ,hinj⟩ := exists_injective_periodic_strip f hf period core regular
  let V := {p | Injective (fderiv ℝ f p)} ∩ (f ⁻¹' U ∩ W)
  have hopen : IsOpen V := (ContinuousLinearMap.isOpen_injective.preimage
    (hf.continuous_fderiv (by simp))).inter ((ho.preimage hf.continuous).inter hw)
  have haxis : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨t,y⟩ ⟨_,hy⟩
    obtain rfl : y = 0 := hy
    exact ⟨regular t, hu t, hwcore t⟩
  obtain ⟨_,W,_,hw,hT,hW,hVW⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hopen haxis
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton 0)))
  let ε := min δ r
  have he : 0 < ε := lt_min hδ hr
  let shrink (p : ℝ × ℝ) := (p.1, ε * (p.2 - 1/2))
  have hs : ContDiff ℝ ∞ shrink := by dsimp [shrink]; fun_prop
  have hsize {y : ℝ} (hy : y ∈ Icc 0 1) : |ε * (y - 1/2)| < ε := by
    rw [abs_mul, abs_of_pos he]
    exact (mul_lt_of_lt_one_right he (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  have hV {p : ℝ × ℝ} (hp : p ∈ unitSquare) : shrink p ∈ V :=
    hVW ⟨hT hp.1, hrW (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      (hsize hp.2).trans_le (min_le_right δ r))⟩
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL (p : ℝ × ℝ) : HasFDerivAt shrink L p :=
    hasFDerivAt_fst.prodMk (((hasFDerivAt_snd).sub_const _).const_smul ε)
  have hiL : Injective L := by
    intro a b hab
    change (a.1, ε * a.2) = (b.1, ε * b.2) at hab
    have hx := congrArg (@Prod.fst ℝ ℝ) hab
    have hy := congrArg (@Prod.snd ℝ ℝ) hab
    exact Prod.ext hx (mul_left_cancel₀ he.ne' hy)
  refine ⟨{ param := f ∘ shrink
            smooth := hf.comp hs
            immersion := fun p hp ↦ ?_
            periodic := fun t _ x ↦ period (ε * (t - 1/2)) x
            embedding := ?_
            increasing := true }, ε, he, rfl, fun _ ↦ rfl, ?_, fun _ hp ↦ (hV hp).2.2⟩
  · rw [fderiv_comp p ((hf.differentiable (by simp)) _) (hL p).differentiableAt, (hL p).fderiv]
    exact (hV hp).1.comp hiL
  · have hmap : MapsTo shrink (Ico 0 1 ×ˢ Icc 0 1) (Ico 0 1 ×ˢ Ioo (-δ) δ) :=
      fun _ hp ↦ ⟨hp.1, abs_lt.mp ((hsize hp.2).trans_le (min_le_left δ r))⟩
    apply hinj.comp _ hmap
    intro a _ b _ hab
    change (a.1, ε * (a.2 - 1/2)) = (b.1, ε * (b.2 - 1/2)) at hab
    have hx := congrArg (@Prod.fst ℝ ℝ) hab
    have hy := congrArg (@Prod.snd ℝ ℝ) hab
    exact Prod.ext hx (sub_left_inj.mp (mul_left_cancel₀ he.ne' hy))
  · rintro _ ⟨p,hp,rfl⟩
    exact (hV hp).2.1

end Turaev94.KirbyCalculus
