/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.FramedAnnuli
import Mathlib.Order.Filter.Bases.Finite

/-!
# Disjoint framed thickenings in the complement of the fixed graph

The spatial component images are compact and pairwise disjoint, also when
viewed with the whole real line as angular parameter. Choose disjoint open
neighborhoods in the graph complement before choosing the ribbon widths.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function Topology

namespace FramedLinkDiagram

variable {m : ℕ} (L : FramedLinkDiagram m)

theorem isCompact_range_curve (i : Fin m) : IsCompact (range (L.curve i)) := by
  rw [← (L.periodic_curve i).image_Icc (by positivity) 0]
  exact isCompact_Icc.image (L.contDiff_curve i).continuous

theorem range_curve_subset_range_lifted (i : Fin m) : range (L.curve i) ⊆ range L.lifted := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,he⟩ := (L.periodic_curve i).exists_mem_Ico₀ (by positivity) t
  exact ⟨(i,⟨u,hu⟩),he.symm⟩

theorem pairwise_disjoint_range_curve : Pairwise (fun i j ↦ Disjoint (range (L.curve i))
    (range (L.curve j))) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨t,rfl⟩ ⟨s,hs⟩
  obtain ⟨x,hx,hex⟩ := (L.periodic_curve i).exists_mem_Ico₀ (by positivity) t
  obtain ⟨y,hy,hey⟩ := (L.periodic_curve j).exists_mem_Ico₀ (by positivity) s
  have he : L.lifted (i,⟨x,hx⟩) = L.lifted (j,⟨y,hy⟩) := hex.symm.trans (hs.symm.trans hey)
  exact hij (congrArg Prod.fst (L.embedded he))

end FramedLinkDiagram

namespace SurgeryPair

variable {m : ℕ} {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
variable (P : SurgeryPair C m)

/-- A simultaneous choice of disjoint open neighborhoods of the surgery components,
each contained in the complement of the entire old ribbon graph. -/
theorem exists_disjoint_component_neighborhoods :
    ∃ U : Fin m → Set Space, (∀ i, IsOpen (U i) ∧ range (P.link.curve i) ⊆ U i ∧
      Disjoint (U i) P.graph.surface.support) ∧ Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
  have hc (i : Fin m) := (P.link.isCompact_range_curve i).isClosed
  have hd : Pairwise (fun i j ↦ Disjoint (𝓝ˢ (range (P.link.curve i)))
      (𝓝ˢ (range (P.link.curve j)))) := fun i j hij ↦
    disjoint_nhdsSet_nhdsSet (hc i) (hc j) (P.link.pairwise_disjoint_range_curve hij)
  obtain ⟨V,hV,hdis⟩ := hd.exists_mem_filter_basis_of_disjoint (fun i ↦ hasBasis_nhdsSet _)
  refine ⟨fun i ↦ V i ∩ P.graph.surface.supportᶜ, fun i ↦ ⟨(hV i).1.inter
    P.graph.surface.isCompact.isClosed.isOpen_compl, ?_, disjoint_compl_left.mono_left inter_subset_right⟩,
    fun i j hij ↦ (hdis hij).mono inter_subset_left inter_subset_left⟩
  exact fun x hx ↦ ⟨(hV i).2 hx, Set.disjoint_left.mp P.disjoint
    (P.link.range_curve_subset_range_lifted i hx)⟩

/-- Disjoint annuli around all the directed surgery cores. In the original projection
the radial vector makes the specified framing correction relative to the blackboard.
The equation of charts fixes this choice, including the sign of the correction. -/
theorem exists_disjoint_framed_annuli :
    ∃ (A : Fin m → Annulus) (ε : Fin m → ℝ),
      Pairwise (fun i j ↦ Disjoint (A i).support (A j).support) ∧
      ∀ i, 0 < ε i ∧ (A i).increasing = true ∧ Disjoint (A i).support P.graph.surface.support ∧
        (∀ p, (A i).param p = P.link.ribbonStrip i (P.link.framing i - P.link.writhe i)
          (p.1, ε i * (p.2 - 1/2))) ∧ ∀ θ, directedCircle (A i) θ = P.link.curve i θ := by
  obtain ⟨U,hU,hdis⟩ := P.exists_disjoint_component_neighborhoods
  choose A ε hε ha hsub hp hcore _ using fun i ↦ P.link.exists_annulus i
    (P.link.framing i - P.link.writhe i) (U i) (hU i).1 (hU i).2.1
  exact ⟨A, ε, fun i j hij ↦ (hdis hij).mono (hsub i) (hsub j), fun i ↦
    ⟨hε i, ha i, (hU i).2.2.mono_left (hsub i), hp i, hcore i⟩⟩

/-- The displayed regular link admits disjoint blackboard thickenings, with the same
parametrized directed cores, avoiding all pieces of the old graph. -/
theorem exists_disjoint_blackboard_annuli :
    ∃ A : Fin m → Annulus, Pairwise (fun i j ↦ Disjoint (A i).support (A j).support) ∧
      ∀ i, (A i).IsBlackboard ∧ Disjoint (A i).support P.graph.surface.support ∧
        ∀ θ, directedCircle (A i) θ = P.link.curve i θ := by
  obtain ⟨U,hU,hdis⟩ := P.exists_disjoint_component_neighborhoods
  choose A ε _ _ hsub _ hcore hbb using fun i ↦
    P.link.exists_annulus i 0 (U i) (hU i).1 (hU i).2.1
  exact ⟨A, fun i j hij ↦ (hdis hij).mono (hsub i) (hsub j), fun i ↦
    ⟨hbb i rfl, (hU i).2.2.mono_left (hsub i), hcore i⟩⟩

end SurgeryPair

end Turaev94.KirbyCalculus
