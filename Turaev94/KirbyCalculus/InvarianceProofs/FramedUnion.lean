/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.FramedAnnuli
import Turaev94.KirbyCalculus.InvarianceProofs.AdjoinFramedAnnuli
import Turaev94.KirbyCalculus.InvarianceProofs.RetainedGraph
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Turaev94.KirbyCalculus.InvarianceProofs.SlabExtension
import Turaev94.KirbyCalculus.InvarianceProofs.SlabPosition
import Turaev94.KirbyCalculus.InvarianceProofs.ClosedGraphTransport
import Turaev94.KirbyCalculus.InvarianceProofs.KirbyCircleProjection

/-!
# The framed surgery annuli and the retained graph in the slab

Start with the absolute framing correction along each directed component. A
single ambient motion, fixed on the old graph, puts all these ribbons in the
open slab. Their union is a closed colored ribbon surface to which the
closed-graph clause of ribbon graph completeness applies.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function
open scoped ContDiff

namespace SpaceIsotopy

/-- Carry the entire annular chart by the endpoint of a Euclidean ambient isotopy. -/
def mapAnnulus (I : SpaceIsotopy) (A : Annulus) : Annulus := by
  let f (x : Space) := I.forward (1,x)
  let g (x : Space) := I.backward (1,x)
  have hf : ContDiff ℝ ∞ f := I.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ g := I.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have inv : LeftInverse g f := I.left_inv 1 ⟨zero_le_one,le_rfl⟩
  refine {
    param := f ∘ A.param
    smooth := hf.comp A.smooth
    immersion := ?_
    periodic := fun s hs t ↦ congrArg f (A.periodic s hs t)
    embedding := fun _ hx _ hy eq ↦ A.embedding hx hy (inv.injective eq)
    increasing := A.increasing }
  intro u hu
  rw [fderiv_comp u (hf.differentiable (by simp) _) (A.smooth.differentiable (by simp) u)]
  have chain := fderiv_comp (A.param u) (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)
  rw [inv.comp_eq_id,fderiv_id] at chain
  have left : LeftInverse (fderiv ℝ g (f (A.param u))) (fderiv ℝ f (A.param u)) :=
    fun v ↦ (DFunLike.congr_fun chain v).symm
  exact left.injective.comp (A.immersion u hu)

end SpaceIsotopy

namespace SurgeryPair

variable {m : ℕ} {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Realize the numbered surgery annuli, with their prescribed normal rotations,
as actual pieces of a colored ribbon graph in the slab. The chart equation records
the radial direction as well as the simultaneous motion of all the cores. -/
theorem exists_adjoined_framed_annuli (P : SurgeryPair C m) (color : Fin m → C) :
    ∃ (I : SpaceIsotopy) (G : ColoredRibbonSurface C [] []) (parts : AdjoinedAnnuli P.graph G m)
      (ε : Fin m → ℝ),
      (∀ t p, p ∈ P.graph.surface.support → I.forward (t,p) = p) ∧
      ∀ i, let a := parts.annuli (.inr i)
        0 < ε i ∧ (G.surface.annulus a).increasing = true ∧ G.annulusColor a = color i ∧
        (∀ u, (G.surface.annulus a).param u = I.forward (1, P.link.ribbonStrip i
          (P.link.framing i - P.link.writhe i) (u.1,ε i * (u.2 - 1/2)))) ∧
        ∀ θ, directedCircle (G.surface.annulus a) θ = I.forward (1,P.link.curve i θ) := by
  obtain ⟨A,ε,sep,hA⟩ := P.exists_disjoint_framed_annuli
  obtain ⟨I,fixed,_,inside⟩ := P.exists_isotopy_into_openSlab (⋃ i, (A i).support)
    (isCompact_iUnion fun i ↦ (A i).isCompact_support)
  let f (p : Space) := I.forward (1,p)
  have inj : Injective f := (show LeftInverse (fun p ↦ I.backward (1,p)) f from
    I.left_inv 1 ⟨zero_le_one,le_rfl⟩).injective
  have support (i) : (I.mapAnnulus (A i)).support = f '' (A i).support :=
    (image_image f (A i).param unitSquare).symm
  obtain ⟨G,parts,ann⟩ := AdjoinedAnnuli.exists_union P.graph (fun i ↦ I.mapAnnulus (A i)) color
    (fun i j ne ↦ by
      dsimp only
      rw [support,support]
      exact disjoint_image_of_injective inj (sep ne))
    (fun i ↦ by
      rw [support,disjoint_left]
      rintro _ ⟨p,hp,rfl⟩ hg
      have eq : f (f p) = f p := fixed 1 _ hg
      exact disjoint_left.mp (hA i).2.2.1 hp (inj eq ▸ hg))
    (fun i p hp ↦ by
      rw [support] at hp
      obtain ⟨x,hx,rfl⟩ := hp
      exact inside x (mem_iUnion.mpr ⟨i,hx⟩))
  refine ⟨I,G,parts,ε,fixed,fun i ↦ ?_⟩
  dsimp only
  rw [(ann i).1]
  obtain ⟨he,ha,_,param,core⟩ := hA i
  exact ⟨he,ha,(ann i).2,fun u ↦ congrArg f (param u),fun θ ↦ congrArg f (core θ)⟩

/-- A sliced representative of the framed union for any surgery pair. The ambient
matching on the fixed graph is simultaneous with transport of the oriented annuli
and their directed boundaries. -/
theorem exists_slicing_framed_union (P : SurgeryPair C m) (color : Fin m → C)
    (generic : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    ∃ (I : SpaceIsotopy) (G : ColoredRibbonSurface C [] []) (parts : AdjoinedAnnuli P.graph G m)
      (ε : Fin m → ℝ) (H : ColoredRibbonSurface C [] []) (D : StandardProjection H)
      (d : D.SlicedProjection) (J : AmbientIsotopy) (R : ColoredRibbonSurface C [] [])
      (slicedParts : AdjoinedAnnuli R H m),
      (∀ t p, p ∈ P.graph.surface.support → I.forward (t,p) = p) ∧
      d.realization = G.isotopyClass ∧ Nonempty (ColoredMatching J P.graph R) ∧
      ∀ i, let a := G.surface.annulus (parts.annuli (.inr i))
        let b := H.surface.annulus (slicedParts.annuli (.inr i))
        0 < ε i ∧ a.increasing = true ∧
          (∀ u, a.param u = I.forward (1, P.link.ribbonStrip i
            (P.link.framing i - P.link.writhe i) (u.1,ε i * (u.2 - 1/2)))) ∧
          (∀ θ, directedCircle a θ = I.forward (1,P.link.curve i θ)) ∧
          J.tangentEndpoint '' a.orientedSupport = b.orientedSupport ∧
          J.endpoint '' a.directedBoundary = b.directedBoundary ∧
          H.annulusColor (slicedParts.annuli (.inr i)) = color i := by
  obtain ⟨I,G,parts,ε,fixed,framed⟩ := P.exists_adjoined_framed_annuli color
  obtain ⟨H,D,d,J,R,slicedParts,realizes,retained,transport⟩ :=
    parts.exists_sliced_representative generic
  refine ⟨I,G,parts,ε,H,D,d,J,R,slicedParts,fixed,realizes,retained,fun i ↦ ?_⟩
  obtain ⟨pos,dir,col,chart,core⟩ := framed i
  obtain ⟨surface,boundary,col'⟩ := transport i
  exact ⟨pos,dir,chart,core,surface,boundary,col'.symm.trans col⟩

/-- The slab slicing tracks the framed push-off of each component and all the old
colored charts by a single Euclidean isotopy. The push-off is the radial-zero
boundary of the thin strip with its prescribed normal rotation. -/
theorem exists_sliced_framed_boundaries (P : SurgeryPair C m) (color : Fin m → C)
    (generic : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    ∃ (H : ColoredRibbonSurface C [] []) (D : StandardProjection H) (_ : D.SlicedProjection)
      (J : SpaceIsotopy) (image retained : ColoredRibbonSurface C [] [])
      (parts : AdjoinedAnnuli retained H m) (ε : Fin m → ℝ),
      Nonempty (ColoredReplacement (fun p q ↦ q = J.forward (1,p)) P.graph image) ∧
      Nonempty (ColoredMatching AmbientIsotopy.refl image retained) ∧
      ∀ i, 0 < ε i ∧ H.annulusColor (parts.annuli (.inr i)) = color i ∧
        (fun s ↦ J.forward (1,P.link.ribbonStrip i (P.link.framing i - P.link.writhe i)
          (s,-ε i / 2))) '' Icc 0 1 = (H.surface.annulus (parts.annuli (.inr i))).directedBoundary := by
  obtain ⟨I,G,old,ε,H,D,d,L,R,parts,fixed,_,⟨M⟩,framed⟩ := P.exists_slicing_framed_union color generic
  obtain ⟨K,hK⟩ := L.exists_spaceIsotopy_eqOn G.surface.isCompact
    (fun _ hp ↦ G.surface.height_mem_Ioo_of_closed hp)
  let J := I.trans K
  have subset : P.graph.surface.support ⊆ G.surface.support := by
    rintro p ((h|h)|h)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact G.surface.band_subset (old.bands i) (old.band_eq i ▸ hi)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact G.surface.annulus_subset (old.annuli (.inl i)) (old.annulus_eq i ▸ hi)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact G.surface.coupon_subset (old.coupons i) (old.coupon_eq i ▸ hi)
  have agrees : EqOn (fun p ↦ J.forward (1,p)) L.endpoint P.graph.surface.support := by
    intro p hp
    change K.forward (1,I.forward (1,p)) = _
    rw [fixed 1 p hp]
    exact hK (subset hp)
  obtain ⟨image,tr,matching⟩ := M.exists_image_of_eqOn J agrees
  refine ⟨H,D,d,J,image,R,parts,ε,tr,matching,fun i ↦ ?_⟩
  obtain ⟨pos,inc,chart,_,_,boundary,col⟩ := framed i
  refine ⟨pos,col,Eq.trans ?_ boundary⟩
  let idx := old.annuli (.inr i)
  let A := G.surface.annulus idx
  change _ = L.endpoint '' A.base (if A.increasing then .bottom else .top)
  change A.increasing = true at inc
  simp only [inc, ↓reduceIte]
  unfold SmoothPatch.base
  rw [image_image]
  apply image_congr
  intro s hs
  have agree := hK (G.surface.annulus_subset idx (mem_image_of_mem A.param
    (show (s,(Base.bottom).coordinate) ∈ unitSquare from ⟨hs,by norm_num [Base.coordinate]⟩)))
  refine Eq.trans ?_ agree
  change K.forward (1,I.forward (1,_)) = K.forward (1,A.param _)
  rw [show A.param (s,Base.bottom.coordinate) = _ from chart (s,Base.bottom.coordinate)]
  simp only [Base.coordinate, zero_sub, mul_neg, mul_one_div]
  ring_nf

/-- With no surgery components, a generic representative of the retained graph
provides a surgery projection, including the parametrized Euclidean transport. -/
theorem exists_projection_empty_link (P : SurgeryPair C 0) (color : Fin 0 → C)
    (generic : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    Nonempty (ColoredSurgeryProjection P color) := by
  obtain ⟨H,D,d,h⟩ := generic P.graph
  obtain ⟨I,⟨M⟩⟩ := (P.graph.isotopyClass_eq_iff H).mp h.symm
  obtain ⟨J,R,_,⟨tr⟩,⟨matching⟩⟩ := M.exists_coloredReplacement
  exact ⟨{
    whole := H
    drawing := D
    sliced := d
    ambient := J
    image := R
    transport := tr
    retained := H
    match_retained := matching
    pieces := AdjoinedAnnuli.empty H
    reparam := Fin.elim0
    matches_core i := i.elim0
    matches_framing i := i.elim0
    matches_color i := i.elim0 }⟩

end SurgeryPair

end Turaev94.KirbyCalculus
