/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionComparison
import all Turaev94.KirbyCalculus.InvarianceProofs.ProjectionComparison
import Turaev94.KirbyCalculus.InvarianceProofs.ReplacementMatching
import Turaev94.KirbyCalculus.InvarianceProofs.SlabLocalization

/-!
# Comparing a spatial model of the slide with a surgery drawing

A model formed by adjoining framed annuli to the original graph can lie in
any position in the open slab. An ambient motion matching its annular charts
and its old graph identifies its colored isotopy class with that of the
sliced surgery projection.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {c : Fin m → C}

private theorem AdjoinedAnnuli.mem_support_iff {G H : ColoredRibbonSurface C [] []}
    (parts : AdjoinedAnnuli G H m) (x : Space) :
    x ∈ H.surface.support ↔ x ∈ G.surface.support ∨
      ∃ i, x ∈ (H.surface.annulus (parts.annuli (.inr i))).support := by
  constructor
  · rintro ((hb | ha) | hq)
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hb
      obtain ⟨i,rfl⟩ := parts.bands.surjective b
      exact .inl (G.surface.band_subset i (parts.band_eq i ▸ hb))
    · obtain ⟨a,ha⟩ := mem_iUnion.mp ha
      obtain ⟨i,rfl⟩ := parts.annuli.surjective a
      cases i with
      | inl i => exact .inl (G.surface.annulus_subset i (parts.annulus_eq i ▸ ha))
      | inr i => exact .inr ⟨i,ha⟩
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hq
      obtain ⟨i,rfl⟩ := parts.coupons.surjective q
      exact .inl (G.surface.coupon_subset i (parts.coupon_eq i ▸ hq))
  · rintro (hg | ⟨i,hi⟩)
    · exact parts.support_subset hg
    · exact H.surface.annulus_subset _ hi

/-- An unsliced model with the prescribed directed and colored annular charts
represents the same closed colored graph as the given surgery projection. -/
theorem ColoredSurgeryProjection.isotopyClass_eq_of_framed_model
    (p : ColoredSurgeryProjection P c) {G : ColoredRibbonSurface C [] []}
    (parts : AdjoinedAnnuli P.graph G m) (J : SpaceIsotopy)
    (graph : ∀ x ∈ P.graph.surface.support, J.forward (1,x) = p.ambient.forward (1,x))
    (ann : ∀ i, let a := parts.annuli (.inr i)
      G.annulusColor a = c i ∧ (G.surface.annulus a).increasing = true ∧
      ∀ u ∈ unitSquare, J.forward (1,(G.surface.annulus a).param u) = (p.alignedAnnulus i).param u) :
    G.isotopyClass = p.whole.isotopyClass := by
  have retained : p.image.surface.support ⊆ p.whole.surface.support :=
    p.retained_eq_image ▸ p.pieces.support_subset
  have target (i : Fin m) : (p.alignedAnnulus i).support ⊆ p.whole.surface.support :=
    p.support_alignedAnnulus i ▸ p.whole.surface.annulus_subset _
  obtain ⟨I,agree⟩ := J.exists_ambientIsotopy_eqOn G.surface.isCompact
    (fun _ hx ↦ G.surface.height_mem_Ioo_of_closed hx) (by
      intro x hx
      apply p.whole.surface.height_mem_Ioo_of_closed
      rcases (parts.mem_support_iff x).mp hx with old | ⟨i,u,hu,rfl⟩
      · rw [graph x old]
        exact retained (p.transport.image_support ▸ mem_image_of_mem _ old)
      · rw [(ann i).2.2 u hu]
        exact target i ⟨u,hu,rfl⟩)
  have old {x : Space} (hx : x ∈ P.graph.surface.support) :
      I.endpoint x = p.ambient.forward (1,x) := (agree (parts.support_subset hx)).trans (graph x hx)
  obtain ⟨M⟩ := ColoredReplacement.nonempty_coloredMatching I
    {p.transport with
      band_patch := fun b u hu ↦ (p.transport.band_patch b u hu).trans
        (old (P.graph.surface.band_subset b ⟨u,hu,rfl⟩)).symm
      annulus_patch := fun a u hu ↦ (p.transport.annulus_patch a u hu).trans
        (old (P.graph.surface.annulus_subset a ⟨u,hu,rfl⟩)).symm
      coupon_patch := fun q u hu ↦ (p.transport.coupon_patch q u hu).trans
        (old (P.graph.surface.coupon_subset q ⟨u,hu,rfl⟩)).symm }
  apply (G.isotopyClass_eq_iff p.whole).mpr
  refine ⟨_,extendMatching parts p.pieces (M.trans p.match_retained) (fun i ↦ ?_)⟩
  let a := parts.annuli (.inr i)
  let A := G.surface.annulus a
  let B := p.alignedAnnulus i
  have chart : EqOn B.param (I.endpoint ∘ A.param) unitSquare := fun u hu ↦
    ((agree (G.surface.annulus_subset a ⟨u,hu,rfl⟩)).trans ((ann i).2.2 u hu)).symm
  have inc : B.increasing = true := by
    unfold B alignedAnnulus
    cases e : (p.whole.surface.annulus (p.pieces.annuli (.inr i))).increasing <;>
      simp [Annulus.changeAngle,Annulus.reverseCoordinates,e]
  have boundary : I.endpoint '' A.directedBoundary = B.directedBoundary := by
    have ha : A.increasing = true := (ann i).2.1
    simp only [Annulus.directedBoundary,inc,ha,↓reduceIte,SmoothPatch.base,image_image]
    exact image_congr fun t ht ↦ (chart ⟨ht,by norm_num [Base.coordinate]⟩).symm
  dsimp only
  rw [← p.orientedSupport_alignedAnnulus,← p.directedBoundary_alignedAnnulus]
  exact ⟨orientedSupport_eq_of_transported_chart I
    (fun x hx ↦ G.surface.in_slab x (G.surface.annulus_subset a hx)) chart,
    boundary,(ann i).1.trans (p.matches_color i).symm⟩

end Turaev94.KirbyCalculus
