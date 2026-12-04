/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.TransportedBlackboard
import Turaev94.KirbyCalculus.InvarianceProofs.AnnularOrientation
import Turaev94.KirbyCalculus.InvarianceProofs.SlabExtension
import Turaev94.KirbyCalculus.InvarianceProofs.ClosedGraphTransport
import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionTransport
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# The transported strip on the support of a sliced annulus

Keep the transported parametrization of the entire input ribbon. It charts the
same embedded annulus that appears in the slicing and has the same distinguished
boundary. In its coordinates the transported link is exactly at radial level
one half. The retained graph travels by the same Euclidean isotopy.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function

private theorem support_eq_fst_image (A : Annulus) : A.support = Prod.fst '' A.orientedSupport := by
  obtain ⟨v,_,positive⟩ := A.exists_positive_normal
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(A.param u,v (A.param u)),⟨u,hu,rfl,positive u hu⟩,rfl⟩
  · rintro ⟨_,⟨u,hu,he,_⟩,rfl⟩
    exact ⟨u,hu,he⟩

/-- Forgetting transverse vectors in a matching of oriented annular supports
gives equality of their embedded point sets. -/
theorem support_image_of_annulus_matching {I : AmbientIsotopy} {A B : Annulus}
    (surf : I.tangentEndpoint '' A.orientedSupport = B.orientedSupport) :
    I.endpoint '' A.support = B.support := by
  rw [support_eq_fst_image A,support_eq_fst_image B,← surf,image_image,image_image]
  rfl

namespace AdjoinedAnnuli

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {G H : ColoredRibbonSurface C [] []} {m : ℕ}

/-- The retained graph is disjoint from each designated surgery annulus. -/
theorem disjoint_adjoined_annulus (parts : AdjoinedAnnuli G H m) (i : Fin m) :
    Disjoint G.surface.support (H.surface.annulus (parts.annuli (.inr i))).support := by
  apply disjoint_left.mpr
  rintro p ((h|h)|h) hi
  · obtain ⟨b,hb⟩ := mem_iUnion.mp h
    rw [parts.band_eq b] at hb
    exact disjoint_left.mp (H.surface.band_annulus _ _) hb hi
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h
    rw [parts.annulus_eq a] at ha
    exact disjoint_left.mp (H.surface.disjoint_annuli
      (parts.annuli.injective.ne (Sum.inl_ne_inr (a := a) (b := i)))) ha hi
  · obtain ⟨q,hq⟩ := mem_iUnion.mp h
    rw [parts.coupon_eq q] at hq
    exact disjoint_left.mp (H.surface.coupon_annulus _ _) hq hi

/-- Every retained piece belongs to the enlarged surface. -/
theorem support_subset (parts : AdjoinedAnnuli G H m) : G.surface.support ⊆ H.surface.support := by
  rintro p ((h|h)|h)
  · obtain ⟨b,hb⟩ := mem_iUnion.mp h
    exact H.surface.band_subset _ (parts.band_eq b ▸ hb)
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact H.surface.annulus_subset _ (parts.annulus_eq a ▸ ha)
  · obtain ⟨q,hq⟩ := mem_iUnion.mp h
    exact H.surface.coupon_subset _ (parts.coupon_eq q ▸ hq)

end AdjoinedAnnuli

/-- At the endpoint of one Euclidean isotopy, the transported input strip
and the sliced surgery piece chart the same subset of space. This includes
every radial level and the actual parametrized link at its central level. -/
theorem SurgeryPair.exists_transported_framing_charts {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {m : ℕ} (P : SurgeryPair C m) (color : Fin m → C)
    (generic : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    ∃ (H : ColoredRibbonSurface C [] []) (D : StandardProjection H) (_ : D.SlicedProjection)
      (J : SpaceIsotopy) (image retained : ColoredRibbonSurface C [] [])
      (parts : AdjoinedAnnuli retained H m) (A : Fin m → Annulus) (ε : Fin m → ℝ),
      Nonempty (ColoredReplacement (fun p q ↦ q = J.forward (1,p)) P.graph image) ∧
      Nonempty (ColoredMatching AmbientIsotopy.refl image retained) ∧
      ∀ i, let b := H.surface.annulus (parts.annuli (.inr i))
        (A i).IsBlackboard ∧ 0 < ε i ∧ (A i).increasing = true ∧ H.annulusColor (parts.annuli (.inr i)) = color i ∧
        (A i).support = b.support ∧ (A i).directedBoundary = b.directedBoundary ∧
        (∀ θ, directedCircle (A i) θ = J.forward (1,P.link.curve i θ)) ∧
        ∀ u, (A i).param u = J.forward (1,P.link.ribbonStrip i (P.link.framing i - P.link.writhe i)
          (u.1,ε i * (u.2 - 1/2))) := by
  obtain ⟨I,G,old,ε,H,D,d,L,R,parts,fixed,_,⟨M⟩,framed⟩ := P.exists_slicing_framed_union color generic
  obtain ⟨K,agree⟩ := L.exists_spaceIsotopy_eqOn G.surface.isCompact
    (fun _ hp ↦ G.surface.height_mem_Ioo_of_closed hp)
  let J := I.trans K
  have graph : EqOn (fun p ↦ J.forward (1,p)) L.endpoint P.graph.surface.support := by
    intro p hp
    change K.forward (1,I.forward (1,p)) = L.endpoint p
    rw [fixed 1 p hp]
    exact agree (old.support_subset hp)
  obtain ⟨image,tr,matching⟩ := M.exists_image_of_eqOn J graph
  let a (i : Fin m) := G.surface.annulus (old.annuli (.inr i))
  refine ⟨H,D,d,J,image,R,parts,fun i ↦ K.mapAnnulus (a i),ε,tr,matching,fun i ↦ ?_⟩
  obtain ⟨pos,inc,chart,core,surf,side,col⟩ := framed i
  have same : EqOn (fun p ↦ K.forward (1,p)) L.endpoint (a i).support :=
    agree.mono (G.surface.annulus_subset _)
  have oriented : (K.mapAnnulus (a i)).orientedSupport =
      (H.surface.annulus (parts.annuli (.inr i))).orientedSupport := by
    apply Eq.trans _ surf
    exact (orientedSupport_eq_of_transported_chart L (fun p hp ↦
      G.surface.in_slab p (G.surface.annulus_subset _ hp)) (fun u hu ↦ same ⟨u,hu,rfl⟩)).symm
  refine ⟨isBlackboard_of_orientedSupport_eq oriented (D.annulus_blackboard _),pos,inc,col,?_,?_,fun θ ↦ congrArg (fun p ↦ K.forward (1,p)) (core θ),
    fun u ↦ congrArg (fun p ↦ K.forward (1,p)) (chart u)⟩
  · exact (image_image (fun p ↦ K.forward (1,p)) (a i).param unitSquare).symm.trans ((image_congr same).trans (support_image_of_annulus_matching surf))
  · have sub : (a i).directedBoundary ⊆ (a i).support := (a i).base_subset_support _
    exact (image_image (fun p ↦ K.forward (1,p)) (fun s ↦ (a i).param
      (s,(if (a i).increasing then Base.bottom else Base.top).coordinate)) (Icc 0 1)).symm.trans
      ((image_congr (same.mono sub)).trans side)

end Turaev94.KirbyCalculus
