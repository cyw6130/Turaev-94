/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponStepMoves
public import Turaev94.RibbonGraphs.Completeness.TransitionAssembly
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Assembly of coupon normalizations at discrete samples

The original material movie supplies the short intervals and center
coincidences. For the sliced representatives chosen at their ends, each
localized correction lies in a prescribed-radius neighborhood of the
corresponding matched coupon tracks. A ranked normalization for each
correction and fixed-coupon comparison give the two original endpoint words.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- Factorization data for a pair of sampled representatives. The original
sampled material path can use different charts. -/
structure LocalizedCouponStep (A B : SlicedSurface s t) (ρ : ℝ) where
  movie : AmbientIsotopy
  matching : ColoredMatching movie A.surface B.surface
  localMotion : AmbientIsotopy
  residual : AmbientIsotopy
  collars : localMotion.symm.FixesCollars
  residualMatching : ColoredMatching residual A.surface (B.surface.moved localMotion.symm collars)
  coupon_indices : residualMatching.coupons = matching.coupons
  supported : ∀ t p, p ∉ Metric.thickening ρ (movie.track (⋃ q, (A.surface.surface.coupon q).support)) →
    localMotion.timeMap t p = p
  factor : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ slab,
    localMotion.timeMap t (residual.timeMap t p) = movie.timeMap (Real.smoothTransition t) p
  fixed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q p, p ∈ (A.surface.surface.coupon q).support →
    residual.timeMap t =ᶠ[𝓝 p] id

/-- For any material tolerance and tube radius, equality of realizations gives
a finite family of localized coupon problems. Their geometric normalized
readings and word comparison on the fixed-coupon pieces suffice. -/
theorem exists_discrete_coupon_reduction (A B : SlicedSurface s t)
    (eq : A.slicing.realization = B.slicing.realization) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (I : AmbientIsotopy) (bad : Finset ℝ) (N : ℕ) (τ : Fin (N+1) → unitInterval)
      (S : Fin (N+1) → SlicedSurface s t)
      (factor : ∀ j : Fin N, LocalizedCouponStep (S j.castSucc) (S j.succ) ρ),
      Nonempty (ColoredMatching I A.surface B.surface) ∧
      (∀ x, x ∈ bad ↔ x ∈ Icc (0 : ℝ) 1 ∧ ¬ Function.Injective (fun q ↦
        (I.timeMap x (CouponFrame.ambientPoint (A.projection.frame q).center)).2.2)) ∧
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = 1 ∧ (∀ j, (τ j).val ∉ bad) ∧
      (S 0).slicing.readWord = A.slicing.readWord ∧ (S (Fin.last N)).slicing.readWord = B.slicing.readWord ∧
      (∀ j : Fin N, let lo := (τ j.castSucc).val; let hi := (τ j.succ).val
        (Ioo lo hi ∩ (bad : Set ℝ)).ncard ≤ 1 ∧
        ∀ t ∈ Icc lo hi, ∀ u ∈ Icc lo hi, ∀ p ∈ A.surface.surface.support,
          dist (I.timeMap u p) (I.timeMap t p) < ε ∧
          ‖I.relativeDerivative t u p - ContinuousLinearMap.id ℝ Space‖ < ε) ∧
      ((∀ j : Fin N, AdmitsCouponNormalization
          ((S j.succ).surface.moved (factor j).localMotion.symm (factor j).collars) (S j.succ)) →
        (∀ j : Fin N, FixedCouponComparison (S j.castSucc)) → WordEquiv true A.slicing.readWord B.slicing.readWord) := by
  classical
  obtain ⟨I,bad,matchI,exception,samples⟩ := exists_short_sliced_coupon_samples A.slicing B.slicing eq
    isCompact_empty (fun _ h ↦ h.elim)
  obtain ⟨N,τ,J,hc,G,D,d,mono,first,last,avoid,lo,hi,cls,_,_,short⟩ := samples ε hε
  let S (j) : SlicedSurface s t := ⟨G j,D j,d j⟩
  have classEq (j) : (S j).slicing.realization = A.surface.isotopyClass :=
    (cls j).trans ((J j).ambientIsotopic_mapColoredSurface A.surface (hc j)).isotopyClass_eq.symm
  have reduce (j : Fin N) : ∃ F : LocalizedCouponStep (S j.castSucc) (S j.succ) ρ,
      AdmitsCouponNormalization ((S j.succ).surface.moved F.localMotion.symm F.collars) (S j.succ) →
      FixedCouponComparison (S j.castSucc) →
      WordEquiv true (S j.castSucc).slicing.readWord (S j.succ).slicing.readWord := by
    obtain ⟨M,m,loc⟩ := exists_localized_coupon_reduction (S j.castSucc) (S j.succ)
      ((classEq _).trans (classEq _).symm)
    obtain ⟨L,R,collar,mr,idx,out,split,fix,word⟩ := loc _ Metric.isOpen_thickening
      (Metric.self_subset_thickening hρ _)
    exact ⟨⟨M,m,L,R,collar,mr,idx,out,split,fix⟩,word⟩
  choose F reduce using reduce
  refine ⟨I,bad,N,τ,S,F,matchI,exception,mono,first,last,avoid,lo,hi,short,?_⟩
  intro normal compare
  rw [← lo,← hi]
  exact wordEquiv_of_discrete_slicings d fun j ↦ reduce j (normal j) (compare j)

end Turaev94.RibbonGraphs.StandardProjection
