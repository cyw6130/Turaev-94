/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.DiagramIsotopySignature
import all Turaev94.KirbyCalculus.MovesProofs.DiagramIsotopySignature
import all Turaev94.KirbyCalculus.MovesProofs.CrossingHomotopy
import all Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection
import all Turaev94.KirbyCalculus.MovesProofs.MixedCrossings
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Additive path integrals for signed crossings

Localize the projected displacement near zero and select the overpassing
branch by depth. For sufficiently small radius this integrates to the
signed crossing count times the common bump integral. Using iterated
one-dimensional integrals also computes the contribution of an open arc,
including a reversed or reparametrized arc.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.CrossingPaths

open Set Function Real Topology Filter MeasureTheory RibbonGraphs PlanarIntersection
open scoped ContDiff

noncomputable section

private abbrev Square := Fin 2 → ℝ
private abbrev T := 2*π

private def kernel (r : ℝ) (p q v w : Space) : ℝ :=
  let d := FramedLinkDiagram.spatialDifference p q
  smoothTransition ((d.2+r)/(2*r)) * density r d.1 * (v.2.2*w.1-v.1*w.2.2)

private def integrand (r : ℝ) (f g : ℝ → Space) (u v : ℝ) : ℝ :=
  kernel r (f u) (g v) (deriv f u) (deriv g v)

private theorem continuous_integrand (r : ℝ) {f g : ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Continuous (uncurry (integrand r f g)) := by
  have d := FramedLinkDiagram.smooth_spatialDifference.continuous.comp
    ((hf.continuous.comp continuous_fst).prodMk (hg.continuous.comp continuous_snd))
  have a := hf.continuous_deriv (by simp)
  have b := hg.continuous_deriv (by simp)
  exact ((smoothTransition.continuous.comp ((d.snd.add continuous_const).div_const _)).mul
    ((continuous_density r).comp d.fst)).mul
    (((a.snd.snd.comp continuous_fst).mul (b.fst.comp continuous_snd)).sub
      ((a.fst.comp continuous_fst).mul (b.snd.snd.comp continuous_snd)))

private def arcIntegral (r : ℝ) (f g : ℝ → Space) (a b : ℝ) : ℝ :=
  ∫ u in a..b, ∫ v in 0..T, integrand r f g u v

private theorem continuous_inner (r : ℝ) {f g : ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Continuous (fun u ↦ ∫ v in 0..T, integrand r f g u v) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (continuous_integrand r hf hg) _ _

private theorem arcIntegral_comp (r : ℝ) {f g : ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (a b : ℝ) :
    arcIntegral r (f ∘ k) g a b = arcIntegral r f g (k a) (k b) := by
  have d (u) := ((hf.differentiable (by simp) (k u)).hasDerivAt.scomp u
    (hk.differentiable (by simp) u).hasDerivAt).deriv
  have e (u v) : integrand r (f ∘ k) g u v = deriv k u * integrand r f g (k u) v := by
    simp only [integrand,d,kernel,comp_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  unfold arcIntegral
  simp only [e,intervalIntegral.integral_const_mul]
  simp_rw [mul_comm (deriv k _)]
  exact intervalIntegral.integral_comp_mul_deriv (fun x _ ↦ (hk.differentiable (by simp) x).hasDerivAt)
    (hk.continuous_deriv (by simp)).continuousOn (continuous_inner r hf hg)

private theorem arcIntegral_add (r : ℝ) {f g : ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a b c : ℝ) : arcIntegral r f g a b + arcIntegral r f g b c = arcIntegral r f g a c :=
  intervalIntegral.integral_add_adjacent_intervals ((continuous_inner r hf hg).intervalIntegrable ..)
    ((continuous_inner r hf hg).intervalIntegrable ..)

private theorem arcIntegral_periodic (r : ℝ) {f g : ℝ → Space} (pf : Periodic f T) (a : ℝ) :
    arcIntegral r f g a (a+T) = arcIntegral r f g 0 T := by
  have dp : Periodic (deriv f) T := fun x ↦ by rw [← deriv_comp_add_const,funext pf]
  have per : Periodic (fun u ↦ ∫ v in 0..T, integrand r f g u v) T := by
    intro t
    simp only [integrand,pf t,dp t]
  simpa only [arcIntegral,zero_add] using per.intervalIntegral_add_eq a 0

private def separation (f g : ℝ → Space) (x : Square) :=
  FramedLinkDiagram.spatialDifference (f (x 0)) (g (x 1))

private theorem smooth_separation {f g : ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (separation f g) := FramedLinkDiagram.smooth_spatialDifference.comp
    ((hf.comp (contDiff_apply ℝ _ 0)).prodMk (hg.comp (contDiff_apply ℝ _ 1)))

private theorem det_separation {f g : ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Square) :
    (fderiv ℝ (Prod.fst ∘ separation f g) x).det =
      (deriv f (x 0)).2.2*(deriv g (x 1)).1-(deriv f (x 0)).1*(deriv g (x 1)).2.2 := by
  let pr (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  let A : Space →L[ℝ] Square := ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))]
  have d := (((hf.differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt.comp x
    (pr 0).hasFDerivAt).sub (((hg.differentiable (by simp) (x 1)).hasDerivAt.hasFDerivAt.comp x
    (pr 1).hasFDerivAt)))
  have repr : Prod.fst ∘ separation f g = A ∘ ((f ∘ pr 0) - (g ∘ pr 1)) := by
    funext y i
    fin_cases i <;> rfl
  rw [repr,(A.hasFDerivAt.comp x d).fderiv,det_plane]
  simp [A,pr]
  ring

private theorem upperMass_eq_integrand {f g : ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {r : ℝ} (hr : 0 < r) {x : Square} (sep : 2*r ≤ ‖separation f g x‖) :
    upperMass r (separation f g) x = integrand r f g (x 0) (x 1) := by
  let d := separation f g x
  have det := det_separation hf hg x
  change ({y | 0 ≤ (separation f g y).2}.indicator _) x =
    smoothTransition ((d.2+r)/(2*r)) * density r d.1 * _
  by_cases small : ‖d.1‖ < r
  · have depth : 2*r ≤ |d.2| := (le_max_iff.mp sep).resolve_left (by linarith)
    rcases (le_abs.mp depth) with lo | hi
    · have one := smoothTransition.one_of_one_le ((one_le_div (by positivity : 0 < 2*r)).mpr (by linarith : 2*r ≤ d.2+r))
      rw [Set.indicator_of_mem (show 0 ≤ d.2 by linarith),one,one_mul]
      change (fderiv ℝ (Prod.fst ∘ separation f g) x).det * density r d.1 = _
      rw [det,mul_comm]
    · have zero := smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith : d.2+r ≤ 0) (by positivity : 0 ≤ 2*r))
      rw [Set.indicator_of_notMem (show ¬0 ≤ d.2 by linarith),zero,zero_mul,zero_mul]
  · have vanish : density r d.1 = 0 := by
      by_contra nz
      exact small (by simpa using density_support hr nz)
    rw [vanish,mul_zero,zero_mul]
    simp only [Set.indicator_apply,mass]
    change (if _ then _ * density r d.1 else 0) = 0
    simp [vanish]

private theorem integral_integrand_eq_arcIntegral {f g : ℝ → Space}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (pf : Periodic f T) (pg : Periodic g T)
    (a r : ℝ) : (∫ x in box a T, integrand r f g (x 0) (x 1)) = arcIntegral r f g 0 T := by
  let I := Icc a (a+T)
  let e := MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)
  have pre : e ⁻¹' (I ×ˢ I) = box a T := by
    ext x
    change (_ ∧ _) ↔ (_ ≤ x ∧ x ≤ _)
    constructor
    · rintro ⟨hu,hv⟩
      exact ⟨fun k ↦ by fin_cases k; exact hu.1; exact hv.1,fun k ↦ by fin_cases k; exact hu.2; exact hv.2⟩
    · exact fun h ↦ ⟨⟨h.1 0,h.2 0⟩,h.1 1,h.2 1⟩
  have push := (volume_preserving_piFinTwo fun _ ↦ ℝ).setIntegral_preimage_emb e.measurableEmbedding
    (uncurry (integrand r f g)) (I ×ˢ I)
  change (∫ x in e ⁻¹' (I ×ˢ I), integrand r f g (x 0) (x 1)) = _ at push
  rw [pre] at push
  rw [push]
  change (∫ y in I ×ˢ I, uncurry (integrand r f g) y ∂(volume.prod volume)) = _
  rw [setIntegral_prod (s := I) (t := I) _ ((continuous_integrand r hf hg).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  have hle : a ≤ a+T := le_add_of_nonneg_right two_pi_pos.le
  simp only [I,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle,uncurry_apply_pair]
  have dp : Periodic (deriv g) T := fun x ↦ by rw [← deriv_comp_add_const,funext pg]
  have changeBase (u) : (∫ v in a..a+T, integrand r f g u v) = ∫ v in 0..T, integrand r f g u v := by
    have per : Periodic (integrand r f g u) T := fun v ↦ by simp only [integrand,pg v,dp v]
    simpa only [zero_add] using per.intervalIntegral_add_eq a 0
  simp_rw [changeBase]
  exact arcIntegral_periodic r pf a

private theorem integral_upperMass_eq_arcIntegral {f g : ℝ → Space}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (pf : Periodic f T) (pg : Periodic g T)
    (a : ℝ) {r : ℝ} (hr : 0 < r) (sep : ∀ x ∈ box a T, 2*r ≤ ‖separation f g x‖) :
    (∫ x in box a T, upperMass r (separation f g) x) = arcIntegral r f g 0 T := by
  have first := setIntegral_congr_fun (μ := volume) measurableSet_Icc (fun x (hx : x ∈ box a T) ↦
    upperMass_eq_integrand hf hg hr (sep x hx))
  exact first.trans (integral_integrand_eq_arcIntegral hf hg pf pg a r)

private theorem eventually_integral_upperMass_eq_arcIntegral {f g : ℝ → Space}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (pf : Periodic f T) (pg : Periodic g T)
    (sep : ∀ u v, f u ≠ g v) (a : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∫ x in box a T, upperMass r (separation f g) x) = arcIntegral r f g 0 T := by
  obtain ⟨ε,hε,b⟩ := isCompact_Icc.exists_forall_le' (s := box a T) (smooth_separation hf hg).continuous.norm.continuousOn
    (fun x _ ↦ norm_pos_iff.mpr (FramedLinkDiagram.spatialDifference_ne (sep _ _)))
  filter_upwards [self_mem_nhdsWithin,(mem_nhdsWithin_of_mem_nhds ∘ Iio_mem_nhds) (by linarith : (0:ℝ) < ε/2)] with r hr small
  exact integral_upperMass_eq_arcIntegral hf hg pf pg a hr (fun x hx ↦ by have := b x hx; change r < ε/2 at small; linarith)

private theorem eventually_arcIntegral_eq_of_homotopy {f g : ℝ × ℝ → Space} (cf : Continuous f) (cg : Continuous g)
    (sf : ∀ t, ContDiff ℝ ∞ (fun u ↦ f (t,u))) (sg : ∀ t, ContDiff ℝ ∞ (fun u ↦ g (t,u)))
    (pf : ∀ t, Periodic (fun u ↦ f (t,u)) T) (pg : ∀ t, Periodic (fun u ↦ g (t,u)) T)
    (sep : ∀ t ∈ Icc (0:ℝ) 1, ∀ u v, f (t,u) ≠ g (t,v)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (fun u ↦ f (0,u)) (fun u ↦ g (0,u)) 0 T =
      arcIntegral r (fun u ↦ f (1,u)) (fun u ↦ g (1,u)) 0 T := by
  let H (z : ℝ × Square) := separation (fun u ↦ f (z.1,u)) (fun u ↦ g (z.1,u)) z.2
  have cont : Continuous H := FramedLinkDiagram.smooth_spatialDifference.continuous.comp
    ((cf.comp (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd))).prodMk
      (cg.comp (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd))))
  obtain ⟨δ,hδ,conserve⟩ := exists_radius_integral_upperMass_eq 0 T two_pi_pos H cont
    (fun t ↦ smooth_separation (sf t) (sg t)) (fun t i x ↦ by
      fin_cases i
      · simp [H,separation,show f (t,x 0+T) = _ from pf t (x 0)]
      · simp [H,separation,show g (t,x 1+T) = _ from pg t (x 1)])
    (fun t ht x _ ↦ FramedLinkDiagram.spatialDifference_ne (sep t ht _ _))
  have atTime t ht := eventually_integral_upperMass_eq_arcIntegral (sf t) (sg t) (pf t) (pg t) (sep t ht) 0
  filter_upwards [atTime 0 ⟨le_rfl,zero_le_one⟩,atTime 1 ⟨zero_le_one,le_rfl⟩,
    self_mem_nhdsWithin,(mem_nhdsWithin_of_mem_nhds ∘ Iio_mem_nhds) hδ] with r h₀ h₁ hr small
  exact h₀.symm.trans ((conserve r hr (le_of_lt small)).trans h₁)

private theorem eventually_arcIntegral_eq_linkingMatrix {m : ℕ} (L : FramedLinkDiagram m) {i j : Fin m} (h : i ≠ j) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (L.curve i) (L.curve j) 0 T =
      -(L.linkingMatrix i j : ℝ) * ∫ y, density r y := by
  obtain ⟨b,bp,hb,bound⟩ := FramedLinkDiagram.exists_common_cut (L.over i j) (fun x hx k ↦ by
    fin_cases k
    · exact ((L.mem_over i j x).mp hx).1
    · exact ((L.mem_over i j x).mp hx).2.1)
  obtain ⟨roots,regular⟩ := L.regular_over h bp hb bound
  obtain ⟨ε,hε,count⟩ := exists_radius_upperMass (b-T) T (L.difference i j) (smooth_separation (L.contDiff_curve i) (L.contDiff_curve j))
    (L.over i j) roots regular
  have toArc := eventually_integral_upperMass_eq_arcIntegral (L.contDiff_curve i) (L.contDiff_curve j)
    (L.periodic_curve i) (L.periodic_curve j) (fun u v e ↦ Set.disjoint_left.mp (L.pairwise_disjoint_range_curve h)
      (mem_range_self u) ⟨v,e.symm⟩) (b-T)
  have coeff : (∑ x ∈ L.over i j, if 0 < (fderiv ℝ (Prod.fst ∘ L.difference i j) x).det then (1:ℝ) else -1) =
      -(L.linkingMatrix i j : ℝ) := by
    rw [L.linkingMatrix_eq_overcrossingSum h]
    exact_mod_cast L.sum_sign_det_difference i j
  filter_upwards [toArc,self_mem_nhdsWithin,(mem_nhdsWithin_of_mem_nhds ∘ Iio_mem_nhds) hε] with r ha hr small
  exact ha.symm.trans ((count r hr (le_of_lt small)).trans (congrArg (· * _) coeff))

end
end Turaev94.KirbyCalculus.CrossingPaths
