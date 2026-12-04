/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnulusMotion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniformly thin ribbons along a family of transverse directions

A compact family of periodic strips is embedded at one common positive
width if all its central circles are embedded and its chart derivatives have
rank two there. Local injectivity of the spacetime chart handles nearby
angles, including the angular seam. Compactness excludes all other collisions.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Function Filter Topology Real
open scoped ContDiff

private abbrev Plane := ℝ × ℝ
private abbrev Level := Icc (0 : ℝ) 1

private theorem exists_injective_neighborhood {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (p : E) (inj : Injective (fderiv ℝ f p)) :
    ∃ U ∈ 𝓝 p, InjOn f U := by
  let L := fderiv ℝ f p
  obtain ⟨g,hg⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let G := g.toContinuousLinearMap
  have eq : G.comp L = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext (LinearMap.congr_fun hg)
  have h := G.hasStrictFDerivAt.comp p (hf.contDiffAt.hasStrictFDerivAt_fderiv (by simp))
  change HasStrictFDerivAt (G ∘ f) (G.comp L) p at h
  rw [eq] at h
  let e := h.toOpenPartialHomeomorph (f' := ContinuousLinearEquiv.refl ℝ _) (G ∘ f)
  exact ⟨e.source,e.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source,
    fun _ hx _ hy he ↦ e.injOn hx hy (congrArg G he)⟩

private theorem injective_spacetime {F : ℝ × Plane → Space} (sm : ContDiff ℝ ∞ F) (t : ℝ) (p : Plane)
    (inj : Injective (fderiv ℝ (fun x ↦ F (t,x)) p)) :
    Injective (fderiv ℝ (fun z ↦ (z.1,F z)) (t,p)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,v⟩ eq
  have full := (hasFDerivAt_fst.prodMk ((sm.differentiable (by simp) (t,p)).hasFDerivAt)).fderiv
  rw [show fderiv ℝ (fun z ↦ (z.1,F z)) (t,p) = _ from full] at eq
  have hs : s = 0 := congrArg Prod.fst eq
  subst s
  have zero : fderiv ℝ F (t,p) (0,v) = 0 := congrArg Prod.snd eq
  have ins : HasFDerivAt (fun x : Plane ↦ (t,x))
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  have fiber :=  ((sm.differentiable (by simp) (t,p)).hasFDerivAt.comp p ins).fderiv
  refine Prod.ext (by rfl) ?_
  change v = 0
  apply inj
  rw [map_zero]
  exact (DFunLike.congr_fun fiber v).trans zero

private theorem core_shift {c : ℝ → Space} (period : Periodic c 1)
    (inj : InjOn c (Ico (0 : ℝ) 1)) {s v : ℝ} (eq : c v = c s) :
    ∃ k : ℤ, v + k • (1 : ℝ) = s := by
  have red (x : ℝ) : c (toIcoMod zero_lt_one 0 x) = c x := period.sub_zsmul_eq _
  have h := inj (toIcoMod_mem_Ico' _ v) (toIcoMod_mem_Ico' _ s) ((red v).trans (eq.trans (red s).symm))
  obtain ⟨k,hk⟩ := (toIcoMod_eq_toIcoMod zero_lt_one).mp h
  exact ⟨k,by linarith only [hk]⟩

private theorem eventually_injective_strip (F : ℝ × Plane → Space) (sm : ContDiff ℝ ∞ F)
    (per : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ioo (-(1/2 : ℝ)) (1/2), Periodic (fun s ↦ F (t,s,y)) 1)
    (emb : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun s ↦ F (t,s,0)) (Ico (0 : ℝ) 1))
    (reg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Injective (fderiv ℝ (fun x ↦ F (t,x)) (s,0))) :
    ∀ᶠ d : Plane in 𝓝 0, ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)),
      F (z.1,z.2.1,d.1) = F (z.1,z.2.2,d.2) →
        (∃ k : ℤ, z.2.2 + k • (1 : ℝ) = z.2.1) ∧ d.1 = d.2 := by
  let K := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  let P (d : Plane) (z : ℝ × Plane) := z ∈ K → F (z.1,z.2.1,d.1) = F (z.1,z.2.2,d.2) →
    (∃ k : ℤ, z.2.2 + k • (1 : ℝ) = z.2.1) ∧ d.1 = d.2
  have h : ∀ᶠ d in 𝓝 (0 : Plane), ∀ z ∈ K, P d z := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    rintro ⟨t,s,v⟩ ⟨ht,hs,hv⟩
    by_cases eq : F (t,v,0) = F (t,s,0)
    · obtain ⟨k,hk⟩ := core_shift (per t ht 0 (by norm_num)) (emb t ht) eq
      let G (z : ℝ × Plane) := (z.1,F z)
      obtain ⟨V,hV,inj⟩ := exists_injective_neighborhood (contDiff_fst.prodMk sm) (t,s,0)
        (injective_spacetime sm t (s,0) (reg t ht s hs))
      let a (z : Plane × (ℝ × Plane)) := (z.2.1,z.2.2.1,z.1.1)
      let b (z : Plane × (ℝ × Plane)) := (z.2.1,z.2.2.2+k • (1 : ℝ),z.1.2)
      have ha : Continuous a := by unfold a; fun_prop
      have hb : Continuous b := by unfold b; fun_prop
      have h₁ : a (0,t,s,v) = (t,s,0) := rfl
      have h₂ : b (0,t,s,v) = (t,s,0) := Prod.ext rfl (Prod.ext hk rfl)
      have thin : ∀ᶠ z : Plane × (ℝ × Plane) in 𝓝 (0,t,s,v), z.1.2 ∈ Ioo (-(1/2 : ℝ)) (1/2) :=
        continuous_fst.snd.continuousAt.eventually (Ioo_mem_nhds (by norm_num : -(1/2:ℝ) < 0) (by norm_num))
      filter_upwards [ha.continuousAt.eventually (h₁ ▸ hV),hb.continuousAt.eventually (h₂ ▸ hV),thin] with z l r yr
      intro hz value
      have shift := (per z.2.1 hz.1 z.1.2 yr).zsmul k z.2.2.2
      have agree : G (a z) = G (b z) := Prod.ext rfl (value.trans shift.symm)
      have he := inj l r agree
      exact ⟨⟨k,(congrArg (fun v : ℝ × Plane ↦ v.2.1) he).symm⟩,congrArg (fun v : ℝ × Plane ↦ v.2.2) he⟩
    · have left : Continuous fun z : Plane × (ℝ × Plane) ↦ F (z.2.1,z.2.2.1,z.1.1) :=
        sm.continuous.comp (by fun_prop)
      have right : Continuous fun z : Plane × (ℝ × Plane) ↦ F (z.2.1,z.2.2.2,z.1.2) :=
        sm.continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun left right).mem_nhds (x := (0,t,s,v)) (Ne.symm eq)] with z neq
      exact fun _ value ↦ (neq value).elim
  exact h.mono fun _ good z hz ↦ good z hz hz

/-- Every sufficiently thin restriction of the entire family is a family of
embedded annuli in the prescribed open set, with its exact strip parameters. -/
theorem exists_uniform_annulus_width (F : ℝ × (ℝ × ℝ) → Space) (sm : ContDiff ℝ ∞ F)
    (per : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ioo (-(1/2 : ℝ)) (1/2), Periodic (fun s ↦ F (t,s,y)) 1)
    (emb : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun s ↦ F (t,s,0)) (Ico (0 : ℝ) 1))
    (reg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Injective (fderiv ℝ (fun x ↦ F (t,x)) (s,0)))
    (U : Set Space) (op : IsOpen U) (inside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, F (t,s,0) ∈ U) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → ∀ (t : Icc (0 : ℝ) 1),
      ∃ A : Annulus, A.increasing = true ∧ A.support ⊆ U ∧
        ∀ p, A.param p = F (t,p.1,ε*(p.2-1/2)) := by
  obtain ⟨d,hd,inject⟩ := Metric.mem_nhds_iff.mp (eventually_injective_strip F sm per emb reg)
  let D (p : ℝ × Plane) := fderiv ℝ (fun x ↦ F (p.1,x)) p.2
  have cont : Continuous D :=
    ((sm.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv (n := 0) contDiff_snd (by simp)).continuous
  let V := {p | Injective (D p)} ∩ F ⁻¹' U
  have hV : IsOpen V := (ContinuousLinearMap.isOpen_injective.preimage cont).inter (op.preimage sm.continuous)
  have near : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ z ∈ unitSquare, (z.1,z.2,y) ∈ V := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z hz
    have h : Continuous (fun p : ℝ × Plane ↦ (p.2.1,p.2.2,p.1)) := by fun_prop
    exact h.continuousAt.eventually (hV.mem_nhds ⟨reg z.1 hz.1 z.2 hz.2,inside _ hz.1 _ hz.2⟩)
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp near
  let δ := min (1/2 : ℝ) (min r d)
  have δpos : 0 < δ := lt_min (by norm_num) (lt_min hr hd)
  refine ⟨δ,δpos,fun ε he hε t ↦ ?_⟩
  let shrink (p : Plane) := (p.1,ε*(p.2-1/2))
  have hsize {y : ℝ} (hy : y ∈ Icc 0 1) : |ε*(y-1/2)| < δ := by
    rw [abs_mul,abs_of_pos he]
    exact (mul_lt_of_lt_one_right he (abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)).trans_le hε
  have nearV {p : Plane} (hp : p ∈ unitSquare) : (t.val,shrink p) ∈ V := by
    apply small _ (t.val,p.1) ⟨t.property,hp.1⟩
    exact (show ε*(p.2-1/2) ∈ Metric.ball 0 r by
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using
        (hsize hp.2).trans_le ((min_le_right ..).trans (min_le_left r d)))
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL (p : Plane) : HasFDerivAt shrink L p :=
    hasFDerivAt_fst.prodMk (((hasFDerivAt_snd).sub_const _).const_smul ε)
  have hiL : Injective L := by
    intro a b eq
    change (a.1,ε*a.2) = (b.1,ε*b.2) at eq
    obtain ⟨fst,snd⟩ := Prod.mk.inj eq
    exact Prod.ext fst (mul_left_cancel₀ he.ne' snd)
  let f (p : Plane) := F (t.val,p)
  have sf : ContDiff ℝ ∞ f := sm.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨{param := f ∘ shrink, smooth := sf.comp (by unfold shrink; fun_prop), increasing := true
           immersion := ?_, periodic := ?_, embedding := ?_},rfl,?_,fun _ ↦ rfl⟩
  · intro p hp
    rw [fderiv_comp p (sf.differentiable (by simp) _) (hL p).differentiableAt,(hL p).fderiv]
    exact (nearV hp).1.comp hiL
  · intro y hy s
    exact per t t.property _ (abs_lt.mp ((hsize hy).trans_le (min_le_left ..))) s
  · intro p hp q hq eq
    have ball {y : ℝ} (hy : y ∈ Icc 0 1) : ε*(y-1/2) ∈ Metric.ball (0 : ℝ) d := by
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using
        (hsize hy).trans_le ((min_le_right ..).trans (min_le_right r d))
    have both : (ε*(p.2-1/2),ε*(q.2-1/2)) ∈ Metric.ball (0 : Plane) d := by
      rw [show (0 : Plane) = (0,0) from rfl,← ball_prod_same]
      exact ⟨ball hp.2,ball hq.2⟩
    obtain ⟨⟨k,hk⟩,hy⟩ := inject both (t.val,p.1,q.1)
      ⟨t.property,Ico_subset_Icc_self hp.1,Ico_subset_Icc_self hq.1⟩ eq
    have mod (x : ℝ) (hx : x ∈ Ico 0 1) : toIcoMod zero_lt_one 0 x = x :=
      (toIcoMod_eq_self zero_lt_one).mpr (by simpa only [zero_add] using hx)
    have ang := congrArg (toIcoMod zero_lt_one 0) hk
    rw [toIcoMod_add_zsmul,mod _ hq.1,mod _ hp.1] at ang
    exact Prod.ext ang.symm (sub_left_inj.mp (mul_left_cancel₀ he.ne' hy))
  · rintro _ ⟨p,hp,rfl⟩
    exact (nearV hp).2

end Turaev94.KirbyCalculus
