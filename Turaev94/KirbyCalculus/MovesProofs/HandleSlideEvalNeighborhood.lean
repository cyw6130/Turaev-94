/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.FramedAnnuli
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import all Turaev94.KirbyCalculus.MovesProofs.HandleSlideSeparated

/-!
# Separating the support of a handle slide from spectator ribbons

The pants and the push-off annulus are compact. Separate their union from
the old graph and the spectator cores before thickening the link. Uniform
width bounds then keep the entire framed strips in the chosen open sets.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m}

/-- The embedded pants including all three boundary curves form a compact set. -/
theorem EmbeddedPants.isCompact_image (S : EmbeddedPants) : IsCompact (S.chart '' pantsDomain) := by
  apply IsCompact.image _ S.smooth.continuous
  have closed : IsClosed pantsDomain :=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_id.add continuous_const).norm).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  apply (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset closed
  exact fun z hz ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1

namespace HandleSlide

/-- The embedded pants together with the annulus specifying the framed longitude. -/
def support (h : HandleSlide P Q) : Set Space :=
  h.pants.chart '' pantsDomain ∪ h.annulus.support

theorem isCompact_support (h : HandleSlide P Q) : IsCompact h.support :=
  h.pants.isCompact_image.union h.annulus.isCompact_support

theorem moving_subset_pants (h : HandleSlide P Q) :
    range (P.link.curve h.moving) ⊆ h.pants.chart '' pantsDomain := by
  rintro _ ⟨t,rfl⟩
  exact ⟨_,inner_mem_pants t,h.bottom_moving t⟩

theorem slid_subset_pants (h : HandleSlide P Q) :
    range (Q.link.curve (h.components h.moving)) ⊆ h.pants.chart '' pantsDomain := by
  rintro _ ⟨t,rfl⟩
  exact ⟨_,outer_mem_pants t,h.top t⟩

theorem moving_subset_support (h : HandleSlide P Q) : range (P.link.curve h.moving) ⊆ h.support :=
  h.moving_subset_pants.trans subset_union_left

theorem slid_subset_support (h : HandleSlide P Q) :
    range (Q.link.curve (h.components h.moving)) ⊆ h.support :=
  h.slid_subset_pants.trans subset_union_left

theorem stationary_subset_support (h : HandleSlide P Q) : range (P.link.curve h.stationary) ⊆ h.support := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,eq⟩ := (P.link.periodic_curve h.stationary).exists_mem_Ico₀ Real.two_pi_pos t
  have frac : u / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu.1 Real.two_pi_pos.le,(div_le_one Real.two_pi_pos).mpr hu.2.le⟩
  refine .inr ⟨(_,0),⟨frac,by norm_num⟩,?_⟩
  rw [h.inner _ frac,h.original,show 2*Real.pi*(u/(2*Real.pi)) = u by field_simp]
  exact eq.symm

/-- Choose open neighborhoods for the local modification and the rest of the
link, separated even when the band passes through the projected spectator diagram. -/
theorem exists_disjoint_support_neighborhoods (h : HandleSlide P Q) :
    ∃ U V : Set Space, IsOpen U ∧ IsOpen V ∧ h.support ⊆ U ∧
      P.graph.surface.support ⊆ V ∧
      (∀ i, i ≠ h.moving → i ≠ h.stationary → range (P.link.curve i) ⊆ V) ∧ Disjoint U V := by
  let M := {i : Fin m // i ≠ h.moving ∧ i ≠ h.stationary}
  let S := ⋃ i : M, range (P.link.curve i)
  have compact : IsCompact S := isCompact_iUnion fun (i : M) ↦ P.link.isCompact_range_curve i
  have sep : Disjoint h.support (P.graph.surface.support ∪ S) := by
    rw [disjoint_union_right]
    constructor
    · exact disjoint_union_left.mpr ⟨h.pants_graph,h.annulus_graph⟩
    · apply disjoint_iUnion_right.mpr
      intro i
      exact disjoint_union_left.mpr ⟨h.pants_disjoint i i.property.1,h.annulus_disjoint i i.property.2⟩
  obtain ⟨U,V,hu,hv,localSub,restSub,dis⟩ := normal_separation h.isCompact_support.isClosed
    (P.graph.surface.isCompact.union compact).isClosed sep
  exact ⟨U,V,hu,hv,localSub,subset_union_left.trans restSub,
    fun i hm hs ↦ (subset_iUnion (fun j : M ↦ range (P.link.curve j)) ⟨i,hm,hs⟩).trans
      (subset_union_right.trans restSub),dis⟩

end HandleSlide

/-- For sufficiently small positive widths, the whole prescribed framed strip
lies in any given open neighborhood of its directed core. -/
theorem FramedLinkDiagram.exists_width_ribbonStrip_subset (L : FramedLinkDiagram m) (i : Fin m)
    (k : ℤ) {U : Set Space} (op : IsOpen U) (sub : range (L.curve i) ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → ∀ u ∈ unitSquare,
      L.ribbonStrip i k (u.1,ε * (u.2-1/2)) ∈ U := by
  let strip := L.ribbonStrip i k
  have mid : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ strip ⁻¹' U := by
    rintro ⟨t,y⟩ ⟨_,rfl : y = 0⟩
    simpa [strip, LinkProjection.ribbonStrip] using sub (mem_range_self (2*Real.pi*t))
  obtain ⟨T,W,_,hw,ht,hzero,inside⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (op.preimage (L.contDiff_ribbonStrip i k).continuous) mid
  obtain ⟨δ,pos,ball⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hzero (mem_singleton 0)))
  refine ⟨δ,pos,fun ε he bound u hu ↦ inside ⟨ht hu.1,ball ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos he]
  have half : |u.2 - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.2.1],by linarith [hu.2.2]⟩
  exact (mul_le_mul_of_nonneg_left half he.le).trans_lt (by linarith)

end Turaev94.KirbyCalculus
