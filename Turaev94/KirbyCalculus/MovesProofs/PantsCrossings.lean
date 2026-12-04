/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.PantsCobordism
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import all Turaev94.KirbyCalculus.MovesProofs.CrossingPaths
import Turaev94.KirbyCalculus.InvarianceProofs.FramedAnnuli

/-!
# Signed crossings on the boundary of the slide pants

Join the two paths in each outer sweep at their matching endpoints. A smooth
change of speed makes the join constant near the seams. The path integral
splits at both seams. The subsequent inner sweeps have closed slices and
can be evaluated separately.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.CrossingPaths

open Function Set Real Filter Topology RibbonGraphs
open scoped ContDiff

noncomputable section

private def phase (u : ℝ) := smoothTransition (1/2 - cos u)

private theorem smooth_phase : ContDiff ℝ ∞ phase :=
  smoothTransition.contDiff.comp (contDiff_const.sub Real.contDiff_cos)

private def joinPaths (p q : ℝ × ℝ → Space) (z : ℝ × ℝ) :=
  if 0 ≤ sin z.2 then p (z.1,phase z.2) else q (z.1,1-phase z.2)

private theorem seam {u : ℝ} (hu : sin u = 0) : cos u = 1 ∨ cos u = -1 := by
  have h := sin_sq_add_cos_sq u
  rw [hu] at h
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith : cos u ^ 2 = 1 ^ 2)

private theorem joinPaths_continuous {p q : ℝ × ℝ → Space} (hp : Continuous p) (hq : Continuous q)
    (left : ∀ t, p (t,0) = q (t,1)) (right : ∀ t, p (t,1) = q (t,0)) :
    Continuous (joinPaths p q) := by
  apply Continuous.if_le _ _ continuous_const (continuous_sin.comp continuous_snd)
  · intro z h
    rcases seam h.symm with e | e
    · have a : phase z.2 = 0 := smoothTransition.zero_of_nonpos (by rw [e]; norm_num : 1/2-cos z.2 ≤ 0)
      simpa only [a,sub_zero] using left z.1
    · have a : phase z.2 = 1 := smoothTransition.one_of_one_le (by rw [e]; norm_num : 1 ≤ 1/2-cos z.2)
      simpa only [a,sub_self] using right z.1
  · exact hp.comp (continuous_fst.prodMk (smooth_phase.continuous.comp continuous_snd))
  · exact hq.comp (continuous_fst.prodMk (continuous_const.sub (smooth_phase.continuous.comp continuous_snd)))

private theorem joinPaths_smooth {p q : ℝ × ℝ → Space} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (left : ∀ t, p (t,0) = q (t,1)) (right : ∀ t, p (t,1) = q (t,0)) (t : ℝ) :
    ContDiff ℝ ∞ (fun u ↦ joinPaths p q (t,u)) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_trichotomy (sin u) 0 with hn | hz | hpos
  · apply (hq.comp (contDiff_const.prodMk (contDiff_const.sub smooth_phase))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_sin continuous_const).mem_nhds hn] with v hv
    exact ite_eq_right (not_le.mpr hv)
  · rcases seam hz with he | he
    · apply (contDiffAt_const (c := p (t,0))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_cos).mem_nhds (show 1/2 < cos u by rw [he]; norm_num)] with v hv
      have z : phase v = 0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hv))
      simp [joinPaths,z,left t]
    · apply (contDiffAt_const (c := p (t,1))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_cos continuous_const).mem_nhds (show cos u < -(1/2) by rw [he]; norm_num)] with v hv
      have z : phase v = 1 := smoothTransition.one_of_one_le (by change cos v < -(1/2) at hv; linarith : 1 ≤ 1/2-cos v)
      simp [joinPaths,z,right t]
  · apply (hp.comp (contDiff_const.prodMk smooth_phase)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_sin).mem_nhds hpos] with v hv
    exact ite_eq_left (le_of_lt hv)

private theorem joinPaths_periodic (p q : ℝ × ℝ → Space) (t : ℝ) :
    Periodic (fun u ↦ joinPaths p q (t,u)) (2*π) :=
  fun _ ↦ by simp only [joinPaths,phase,cos_add_two_pi,sin_add_two_pi]

private theorem arcIntegral_congr {p q : ℝ → Space} (g : ℝ → Space) {a b : ℝ} (le : a ≤ b)
    (eq : EqOn p q (Ioo a b)) (r : ℝ) : arcIntegral r p g a b = arcIntegral r q g a b := by
  apply intervalIntegral.integral_congr_Ioo_of_le le
  intro x hx
  simp only [integrand,eq hx,eq.deriv isOpen_Ioo hx]

private theorem arcIntegral_joinPaths (r : ℝ) {p q : ℝ × ℝ → Space} {g : ℝ → Space}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hg : ContDiff ℝ ∞ g)
    (left : ∀ t, p (t,0) = q (t,1)) (right : ∀ t, p (t,1) = q (t,0)) (t : ℝ) :
    arcIntegral r (fun u ↦ joinPaths p q (t,u)) g 0 (2*π) =
      arcIntegral r (fun u ↦ p (t,u)) g 0 1 + arcIntegral r (fun u ↦ q (t,u)) g 0 1 := by
  rw [← arcIntegral_add r (joinPaths_smooth hp hq left right t) hg 0 π (2*π)]
  have first : EqOn (fun u ↦ joinPaths p q (t,u)) ((fun u ↦ p (t,u)) ∘ phase) (Ioo 0 π) :=
    fun _ hu ↦ ite_eq_left (sin_pos_of_pos_of_lt_pi hu.1 hu.2).le
  have last : EqOn (fun u ↦ joinPaths p q (t,u)) ((fun u ↦ q (t,u)) ∘ (fun u ↦ 1-phase u)) (Ioo π (2*π)) :=
    fun u hu ↦ ite_eq_right (by
      have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu.1) (show u-π < π by linarith [hu.2])
      rw [sin_sub_pi] at h
      linarith)
  have psm : ContDiff ℝ ∞ (fun u ↦ p (t,u)) := hp.comp (contDiff_const.prodMk contDiff_id)
  have qsm : ContDiff ℝ ∞ (fun u ↦ q (t,u)) := hq.comp (contDiff_const.prodMk contDiff_id)
  rw [arcIntegral_congr g pi_pos.le first,arcIntegral_congr g (by linarith [pi_pos]) last,
    arcIntegral_comp r psm hg smooth_phase,
    arcIntegral_comp r qsm hg (contDiff_const.sub smooth_phase)]
  have a : phase 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num : (1:ℝ)/2-cos 0 ≤ 0)
  have b : phase π = 1 := smoothTransition.one_of_one_le (by norm_num : 1 ≤ (1:ℝ)/2-cos π)
  have c : phase (2*π) = 0 := smoothTransition.zero_of_nonpos (by norm_num : (1:ℝ)/2-cos (2*π) ≤ 0)
  rw [a,b,c,sub_self,sub_zero]

private theorem eventually_arcIntegral_pair {p q : ℝ × ℝ → Space} {g : ℝ → Space}
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hg : ContDiff ℝ ∞ g) (pg : Periodic g (2*π))
    (left : ∀ t, p (t,0) = q (t,1)) (right : ∀ t, p (t,1) = q (t,0))
    (avoid : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ v, p (t,u) ≠ g v ∧ q (t,u) ≠ g v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      arcIntegral r (fun u ↦ p (0,u)) g 0 1 + arcIntegral r (fun u ↦ q (0,u)) g 0 1 =
      arcIntegral r (fun u ↦ p (1,u)) g 0 1 + arcIntegral r (fun u ↦ q (1,u)) g 0 1 := by
  have h := eventually_arcIntegral_eq_of_homotopy (joinPaths_continuous hp.continuous hq.continuous left right)
    (hg.continuous.comp continuous_snd) (joinPaths_smooth hp hq left right) (fun _ ↦ hg)
    (joinPaths_periodic p q) (fun _ ↦ pg) (fun t ht u v ↦ ?_)
  · simpa only [comp_apply,arcIntegral_joinPaths _ hp hq hg left right] using h
  · have lo : 0 ≤ phase u := smoothTransition.nonneg _
    have hi : phase u ≤ 1 := smoothTransition.le_one _
    change joinPaths p q (t,u) ≠ g v
    unfold joinPaths
    split_ifs
    · exact (avoid t ht _ ⟨lo,hi⟩ v).1
    · exact (avoid t ht _ ⟨by linarith,by linarith⟩ v).2

private theorem eventually_arcIntegral_loop {p : ℝ × ℝ → Space} {g : ℝ → Space}
    (hp : ContDiff ℝ ∞ p) (hg : ContDiff ℝ ∞ g) (pg : Periodic g (2*π))
    (closed : ∀ t, p (t,0) = p (t,1))
    (avoid : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ v, p (t,u) ≠ g v) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (fun u ↦ p (0,u)) g 0 1 = arcIntegral r (fun u ↦ p (1,u)) g 0 1 := by
  let q (z : ℝ × ℝ) := p (z.1,0)
  have h := eventually_arcIntegral_pair (q := q) hp (hp.comp (contDiff_fst.prodMk contDiff_const) : ContDiff ℝ ∞ q)
    hg pg (fun _ ↦ rfl) (fun t ↦ (closed t).symm) (fun t ht u hu v ↦
      ⟨avoid t ht u hu v,avoid t ht 0 ⟨le_rfl,zero_le_one⟩ v⟩)
  have constant (r t : ℝ) : arcIntegral r (fun u ↦ q (t,u)) g 0 1 = 0 := by
    simp [arcIntegral,integrand,q,kernel,deriv_const]
  simpa only [constant,add_zero] using h

private theorem eventually_arcIntegral_pants (P : EmbeddedPants) {g : ℝ → Space}
    (hg : ContDiff ℝ ∞ g) (pg : Periodic g (2*π)) (sep : Disjoint (P.chart '' pantsDomain) (range g)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      arcIntegral r (P.chart ∘ circleMap 0 3) g 0 (2*π) =
      arcIntegral r (P.chart ∘ circleMap (-1) (1/4)) g 0 (2*π) +
      arcIntegral r (P.chart ∘ circleMap 1 (1/4)) g 0 (2*π) := by
  obtain ⟨H,J,smooth,inside,edges,join,loops,outer,inner⟩ := P.exists_boundary_homotopies
  have ne {p : Space} (hp : p ∈ P.chart '' pantsDomain) (v : ℝ) : p ≠ g v :=
    fun eq ↦ disjoint_left.mp sep hp ⟨v,eq.symm⟩
  have h := eventually_arcIntegral_pair (smooth true).1 (smooth false).1 hg pg
    (fun t ↦ (edges t).1) (fun t ↦ (edges t).2) (fun t ht u hu v ↦
      ⟨ne (inside true t ht u hu).1 v,ne (inside false t ht u hu).1 v⟩)
  have jj b := eventually_arcIntegral_loop (smooth b).2 hg pg (loops b)
    (fun t ht u hu v ↦ ne (inside b t ht u hu).2 v)
  filter_upwards [h,jj true,jj false] with r eq e₁ e₂
  let a (u : ℝ) := π*u-π/2
  have negCircle (c : ℂ) (d θ : ℝ) : -circleMap c d θ = circleMap (-c) d (θ+π) := by
    simp [circleMap,add_mul,Complex.exp_add]; ring
  have old₁ : (fun u ↦ H true (0,u)) = (P.chart ∘ circleMap 0 3) ∘ a := funext fun u ↦ (outer u).1
  have old₂ : (fun u ↦ H false (0,u)) = (P.chart ∘ circleMap 0 3) ∘ (fun u ↦ a u+π) := by
    funext u
    simpa [Function.comp_def,a,negCircle] using (outer u).2
  have new₁ : (fun u ↦ J true (1,u)) = (P.chart ∘ circleMap 1 (1/4)) ∘ (fun u ↦ 2*a u) :=
    funext fun u ↦ (inner u).1
  have new₂ : (fun u ↦ J false (1,u)) = (P.chart ∘ circleMap (-1) (1/4)) ∘ (fun u ↦ 2*a u+π) := by
    funext u
    simpa [Function.comp_def,a,negCircle] using (inner u).2
  simp only [funext (join true),funext (join false),old₁,old₂] at eq
  rw [e₁,e₂,new₁,new₂] at eq
  have s c d := P.smooth.comp (contDiff_circleMap c d)
  have pp (c : ℂ) (d : ℝ) : Periodic (P.chart ∘ circleMap c d) (2*π) := (periodic_circleMap c d).comp P.chart
  have sa : ContDiff ℝ ∞ a := by unfold a; fun_prop
  rw [arcIntegral_comp r (s _ _) hg sa,arcIntegral_comp r (s _ _) hg (sa.add contDiff_const),
    arcIntegral_comp r (s _ _) hg (contDiff_const.mul sa),arcIntegral_comp r (s _ _) hg ((contDiff_const.mul sa).add contDiff_const)] at eq
  have a₀ : a 0 = -π/2 := by dsimp [a]; ring
  have a₁ : a 1 = π/2 := by dsimp [a]; ring
  rw [a₀,a₁,show -π/2+π = π/2 by ring,arcIntegral_add r (s _ _) hg,
    show π/2+π = -π/2+2*π by ring,arcIntegral_periodic r (pp _ _),
    show 2*(-π/2) = -π by ring,show 2*(π/2) = -π+2*π by ring,
    arcIntegral_periodic r (pp _ _),neg_add_cancel,show -π+2*π+π = 2*π by ring] at eq
  rwa [add_comm] at eq

end
end Turaev94.KirbyCalculus.CrossingPaths
