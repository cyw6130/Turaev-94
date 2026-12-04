/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideSignature
import all Turaev94.KirbyCalculus.MovesProofs.PantsCrossings
import all Turaev94.KirbyCalculus.MovesProofs.CrossingPaths
import all Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection
import Turaev94.KirbyCalculus.InvarianceProofs.FramedAnnuli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The linking form of a geometric handle slide

Against an untouched component the two incoming circles of the pants
contribute additively. For the stationary component the framed parallel
contributes its prescribed longitude. Against any other component the
push-off annulus deforms the parallel back to the stationary curve.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.HandleSlide

open CategoryTheory Set Function Real RibbonGraphs Filter Topology CrossingPaths PlanarIntersection MeasureTheory
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m} (h : HandleSlide P Q)

private theorem periodic_eq_of_cut {f g : ℝ → Space} (pf : Periodic f (2*π)) (pg : Periodic g (2*π))
    (eq : ∀ u ∈ Ico 0 (2*π), f u = g u) : f = g := by
  funext u
  have both : Periodic (fun x ↦ (f x,g x)) (2*π) := fun x ↦ Prod.ext (pf x) (pg x)
  obtain ⟨v,hv,e⟩ := both.exists_mem_Ico₀ two_pi_pos u
  exact (congrArg Prod.fst e).trans ((eq v hv).trans (congrArg Prod.snd e).symm)

private theorem arcIntegral_parallel {k : Fin m} (hk : k ≠ h.stationary) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (h.parallel.curve 1) (P.link.curve k) 0 (2*π) =
      arcIntegral r (P.link.curve h.stationary) (P.link.curve k) 0 (2*π) := by
  let f (z : ℝ × ℝ) := h.annulus.param (z.2/(2*π),smoothTransition z.1)
  have sf : ContDiff ℝ ∞ f := h.annulus.smooth.comp
    ((contDiff_snd.div_const _).prodMk (smoothTransition.contDiff.comp contDiff_fst))
  have pf t : Periodic (fun u ↦ f (t,u)) (2*π) := by
    intro u
    change h.annulus.param ((u+2*π)/(2*π),_) = _
    rw [add_div,div_self two_pi_pos.ne']
    exact h.annulus.periodic _ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩ _
  have inside {u : ℝ} (hu : u ∈ Ico 0 (2*π)) : u/(2*π) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu.1 two_pi_pos.le,(div_le_one two_pi_pos).mpr hu.2.le⟩
  have curves (t u) : f (t,u) ∈ h.annulus.support := by
    obtain ⟨v,hv,e⟩ := (pf t).exists_mem_Ico₀ two_pi_pos u
    exact ⟨_,⟨inside hv,smoothTransition.nonneg _,smoothTransition.le_one _⟩,e.symm⟩
  have first : (fun u ↦ f (0,u)) = P.link.curve h.stationary := periodic_eq_of_cut (pf 0) (P.link.periodic_curve _) (by
    intro u hu
    have e := h.inner _ (inside hu)
    rw [show 2*π*(u/(2*π)) = u by field_simp,h.original] at e
    simpa [f] using e)
  have last : (fun u ↦ f (1,u)) = h.parallel.curve 1 := periodic_eq_of_cut (pf 1) (h.parallel.periodic_curve _) (by
    intro u hu
    have e := h.outer _ (inside hu)
    rw [show 2*π*(u/(2*π)) = u by field_simp] at e
    simpa [f] using e)
  have hom := eventually_arcIntegral_eq_of_homotopy (f := f) (g := fun z ↦ P.link.curve k z.2)
    sf.continuous ((P.link.contDiff_curve k).continuous.comp continuous_snd)
    (fun _ ↦ sf.comp (contDiff_const.prodMk contDiff_id)) (fun _ ↦ P.link.contDiff_curve k)
    pf (fun _ ↦ P.link.periodic_curve k) (fun t _ u v e ↦ disjoint_left.mp (h.annulus_disjoint k hk)
      (curves t u) ⟨v,e.symm⟩)
  filter_upwards [hom] with r e
  simpa only [first,last] using e.symm

private theorem arcIntegral_oriented_parallel (r : ℝ) (k : Fin m) :
    arcIntegral r (fun t ↦ h.parallel.curve 1 (if h.sameDirection then t else -t)) (P.link.curve k) 0 (2*π) =
      (if h.sameDirection then (1:ℝ) else -1) * arcIntegral r (h.parallel.curve 1) (P.link.curve k) 0 (2*π) := by
  cases dir : h.sameDirection
  · simp only [Bool.false_eq_true,↓reduceIte,neg_one_mul]
    change arcIntegral r (h.parallel.curve 1 ∘ Neg.neg) _ _ _ = _
    rw [arcIntegral_comp r (h.parallel.contDiff_curve _) (P.link.contDiff_curve k) contDiff_neg,
      neg_zero,arcIntegral,intervalIntegral.integral_symm]
    apply congrArg Neg.neg
    have e := arcIntegral_periodic r (g := P.link.curve k) (h.parallel.periodic_curve 1) (-(2*π))
    simpa only [arcIntegral,neg_add_cancel] using e
  · simp

/-- Mixed linking-number additivity for the band sum, including the pairing
with the stationary component and both orientations of its framed parallel. -/
theorem linkingMatrix_moving_of_ne (k : Fin m) (hk : k ≠ h.moving) :
    Q.link.linkingMatrix (h.components h.moving) (h.components k) =
      P.link.linkingMatrix h.moving k + (if h.sameDirection then 1 else -1) * P.link.linkingMatrix h.stationary k := by
  let g := P.link.curve k
  have out : h.pants.chart ∘ circleMap 0 3 = Q.link.curve (h.components h.moving) := funext h.top
  have mov : h.pants.chart ∘ circleMap (-1) (1/4) = P.link.curve h.moving := funext h.bottom_moving
  have par : h.pants.chart ∘ circleMap 1 (1/4) = _ := funext h.bottom_parallel
  have fixed : Q.link.curve (h.components k) = g := funext (h.curves_eq k hk)
  have balance := eventually_arcIntegral_pants h.pants (P.link.contDiff_curve k) (P.link.periodic_curve k) (h.pants_disjoint k hk)
  have unchanged := eventually_arcIntegral_eq_linkingMatrix P.link hk.symm
  have changed := eventually_arcIntegral_eq_linkingMatrix Q.link (h.components.injective.ne hk.symm)
  rw [fixed] at changed
  have other : ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (h.parallel.curve 1) g 0 (2*π) =
      -(P.link.linkingMatrix h.stationary k : ℝ) * ∫ y, density r y := by
    by_cases eq : k = h.stationary
    · have gl : g = h.parallel.curve 0 := by unfold g; rw [eq,funext h.original]
      rw [gl,eq,FramedLinkDiagram.linkingMatrix_diag,← h.longitude,h.parallel.linkingMatrix_symm 0 1]
      exact eventually_arcIntegral_eq_linkingMatrix h.parallel (by decide : (1:Fin 2) ≠ 0)
    · filter_upwards [h.arcIntegral_parallel eq,eventually_arcIntegral_eq_linkingMatrix P.link (Ne.symm eq)] with r he hc
      exact he.trans hc
  have final := balance.and (changed.and (unchanged.and (other.and self_mem_nhdsWithin)))
  obtain ⟨r,e,after,before,parallel,hr⟩ := final.exists
  rw [out,mov,par,h.arcIntegral_oriented_parallel] at e
  change arcIntegral r _ g _ _ = arcIntegral r _ g _ _ + _ * arcIntegral r _ g _ _ at e
  rw [after,before,parallel] at e
  have pos := integral_density_pos (show 0 < r from hr)
  cases dir : h.sameDirection <;> simp only [dir,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at e ⊢
  all_goals
    apply Int.cast_injective (α := ℝ)
    push_cast
    apply mul_right_cancel₀ pos.ne'
    linarith only [e]

include h in
/-- The surgery forms of a geometric handle slide have the same signature. -/
theorem signature_eq : P.link.signature = Q.link.signature :=
  h.signature_eq_of_mixed h.linkingMatrix_moving_of_ne

end Turaev94.KirbyCalculus.HandleSlide
