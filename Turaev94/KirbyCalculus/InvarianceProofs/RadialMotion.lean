/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnulusCoordinates
public import Turaev94.KirbyCalculus.InvarianceProofs.SupportedMotion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Ambient motion between the radial circles of an annular chart

Near a fixed radial circle, extend the change of level by using the angular
coordinate in spatial neighborhoods and a smooth partition of unity. The
resulting small displacement has compact support in the prescribed open
set. The radial levels reachable by composing these motions form an open
and closed subset of the interval.
-/

@[expose] public section

namespace Turaev94

open RibbonGraphs KirbyCalculus Set Filter Function Topology Real
open scoped ContDiff Manifold

namespace RibbonGraphs.Annulus

private abbrev Level := Icc (0 : ℝ) 1

private theorem exists_radial_extension (A : Annulus) (r : Level) {U : Set Space}
    (openU : IsOpen U) (sub : A.support ⊆ U) :
    ∃ (F : ℝ × Space → Space) (K : Set Space), ContDiff ℝ ∞ F ∧ IsCompact K ∧
      (∀ t p, p ∉ U ∩ K → F (t,p) = 0) ∧
      ∀ (v : Level) t, F (v,A.radianCircle r t) = A.radianCircle v t := by
  let L := A.regularSpatialLoop r
  have compact : IsCompact (range L.curve) := by
    rw [← L.periodic.image_Icc two_pi_pos 0]
    exact isCompact_Icc.image L.smooth.continuous
  have inside (s : ℝ) : L.curve s ∈ A.support := by
    obtain ⟨u,hu,he⟩ := (A.periodic _ r.property).exists_mem_Ico₀ zero_lt_one (s/(2*π))
    exact ⟨(u,r),⟨Ico_subset_Icc_self hu,r.property⟩,he.symm⟩
  obtain ⟨R,all⟩ := A.isCompact_support.isBounded.subset_ball (0 : Space)
  let O := U ∩ Metric.ball (0 : Space) R
  have ho : IsOpen O := openU.inter Metric.isOpen_ball
  let T (z : ℝ × Space) := {v : Space | (z.2 ∉ O → v = 0) ∧
    ∀ (w : Level) (s : ℝ), w.val = z.1 → L.curve s = z.2 → v = A.radianCircle w s}
  have convex (z) : Convex ℝ (T z) := by
    intro x hx y hy a b _ _ sum
    constructor
    · intro he
      simp [(hx.1 he),(hy.1 he)]
    · intro w s hw hs
      rw [hx.2 w s hw hs,hy.2 w s hw hs,← add_smul,sum,one_smul]
  obtain ⟨F,value⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ,ℝ × Space)) (n := (⊤ : ℕ∞)) convex (fun z ↦ by
      by_cases core : z.2 ∈ range L.curve
      · obtain ⟨s,hs⟩ := core
        obtain ⟨V,θ,hV,hit,smooth,angle⟩ := L.exists_local_angle s
        let W := (Prod.snd : ℝ × Space → Space) ⁻¹' (V ∩ O)
        have op : IsOpen W := (hV.inter ho).preimage continuous_snd
        have hz : z ∈ W := by
          change z.2 ∈ V ∩ O
          exact hs ▸ (show L.curve s ∈ V ∩ O from ⟨hit,sub (inside s),all (inside s)⟩)
        refine ⟨W,op.mem_nhds hz,fun y ↦ A.param (θ y.2/(2*π),y.1),?_,?_⟩
        · apply ContDiffOn.contMDiffOn
          apply A.smooth.comp_contDiffOn
          exact ((smooth.comp contDiff_snd.contDiffOn (show MapsTo Prod.snd W V from fun _ h ↦ h.1)).div_const _).prodMk contDiff_fst.contDiffOn
        · intro y hy
          refine ⟨fun no ↦ (no hy.2).elim,fun w t hw ht ↦ ?_⟩
          dsimp only
          rw [← hw,← ht]
          change A.radianCircle w (θ (L.curve t)) = A.radianCircle w t
          exact congrArg (A.periodic_radianCircle w).lift (angle t (ht.symm ▸ (show y.2 ∈ V from hy.1)))
      · let W := (Prod.snd : ℝ × Space → Space) ⁻¹' (range L.curve)ᶜ
        have op : IsOpen W := compact.isClosed.isOpen_compl.preimage continuous_snd
        exact ⟨W,op.mem_nhds core,fun _ ↦ 0,contMDiffOn_const,fun y hy ↦
          ⟨fun _ ↦ rfl,fun _ t _ ht ↦ (hy ⟨t,ht⟩).elim⟩⟩)
  refine ⟨F,Metric.closedBall 0 R,F.contMDiff.contDiff,isCompact_closedBall _ _,fun t p no ↦ ?_,
    fun w t ↦ (value _).2 w t rfl rfl⟩
  exact (value (t,p)).1 fun hp ↦ no ⟨hp.1,Metric.ball_subset_closedBall hp.2⟩

/-- Move one parametrized radial circle of an annulus to another using a
Euclidean ambient isotopy supported in any prescribed neighborhood. -/
theorem exists_isotopy_radial_levels (A : Annulus) (r v : Icc (0 : ℝ) 1) {U : Set Space}
    (op : IsOpen U) (sub : A.support ⊆ U) :
    ∃ I : SpaceIsotopy, (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ U, I.forward (t,p) = p) ∧
      ∀ t, I.forward (1,A.radianCircle r t) = A.radianCircle v t := by
  exact SpaceIsotopy.exists_of_local_extensions (fun w ↦ A.exists_radial_extension w op sub) r v

end RibbonGraphs.Annulus

end Turaev94
