/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.LabeledMotion
import all Turaev94.KirbyCalculus.MovesProofs.SpaceImage
import all Turaev94.KirbyCalculus.MovesProofs.ReplacementAttachments
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeWindow
import all Turaev94.KirbyCalculus.InvarianceProofs.ClosedGraphTransport
import Turaev94.RibbonGraphs.RealizationProofs.OrientedTransport

/-!
# Transport of the surgery sum under diagram isotopy

Apply the endpoint matching to the original colored graph before moving
both sets of ribbon charts along the projection's Euclidean isotopy. The
same sliced whole graph is then a drawing of the source pair after the
component permutation and change of angular parameters.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private def transportMatching {G H A B : ColoredRibbonSurface C [] []}
    (J : SpaceIsotopy) (M : ColoredMatching AmbientIsotopy.refl G H)
    (a : ColoredReplacement (fun x y ↦ y = J.endMap x) G A)
    (b : ColoredReplacement (fun x y ↦ y = J.endMap x) H B) :
    ColoredMatching AmbientIsotopy.refl A B := by
  let bands := a.bands.symm.trans (M.bands.trans b.bands)
  let annuli := a.annuli.symm.trans (M.annuli.trans b.annuli)
  let coupons := a.coupons.symm.trans (M.coupons.trans b.coupons)
  have patch {U V X Y : SmoothPatch} (old : AmbientIsotopy.refl.tangentEndpoint '' U.orientedSupport = V.orientedSupport)
      (p : ∀ u ∈ unitSquare, X.param u = J.endMap (U.param u))
      (q : ∀ u ∈ unitSquare, Y.param u = J.endMap (V.param u)) :
      AmbientIsotopy.refl.tangentEndpoint '' X.orientedSupport = Y.orientedSupport := by
    simp only [AmbientIsotopy.tangentEndpoint_refl,image_id] at old ⊢
    exact (J.image_oriented p).symm.trans ((congrArg _ old).trans (J.image_oriented q))
  have base {U V X Y : SmoothPatch} (d e : Base) (old : AmbientIsotopy.refl.endpoint '' U.base d = V.base e)
      (p : ∀ u ∈ unitSquare, X.param u = J.endMap (U.param u))
      (q : ∀ u ∈ unitSquare, Y.param u = J.endMap (V.param u)) :
      AmbientIsotopy.refl.endpoint '' X.base d = Y.base e := by
    change id '' _ = _ at old ⊢
    simp only [image_id] at old ⊢
    exact (ColoredReplacement.base_image p d).symm.trans ((congrArg _ old).trans (ColoredReplacement.base_image q e))
  refine {
    bands := bands, annuli := annuli, coupons := coupons
    band_surface := ?_, band_bases := ?_, band_color := ?_
    annulus_surface := ?_, annulus_direction := ?_, annulus_color := ?_
    coupon_surface := ?_, coupon_bases := ?_, coupon_attachments := ?_, coupon_boundary := ?_, coupon_color := ?_ }
  all_goals intro i
  all_goals first | obtain ⟨i,rfl⟩ := a.bands.surjective i | obtain ⟨i,rfl⟩ := a.annuli.surjective i | obtain ⟨i,rfl⟩ := a.coupons.surjective i
  all_goals simp only [bands,annuli,coupons,Equiv.trans_apply,Equiv.symm_apply_apply]
  · exact patch (M.band_surface i) (a.band_patch i) (b.band_patch _)
  · obtain ⟨e,ds,hb⟩ := M.band_bases i
    exact ⟨e,(congrArg e (a.band_direction i).symm).trans (ds.trans (b.band_direction _)),
      fun d ↦ base d (e d) (hb d) (a.band_patch _) (b.band_patch _)⟩
  · exact (a.band_color _).symm.trans ((M.band_color i).trans (b.band_color _))
  · exact patch (M.annulus_surface i) (a.annulus_patch i) (b.annulus_patch _)
  · simp only [Annulus.directedBoundary,← a.annulus_direction,← b.annulus_direction]
    exact base _ _ (M.annulus_direction i) (a.annulus_patch _) (b.annulus_patch _)
  · exact (a.annulus_color _).symm.trans ((M.annulus_color i).trans (b.annulus_color _))
  · exact patch (M.coupon_surface i) (a.coupon_patch _) (b.coupon_patch _)
  · exact fun e ↦ base e e (M.coupon_bases i e) (a.coupon_patch _) (b.coupon_patch _)
  · intro e
    have old := M.coupon_attachments i e
    change List.map (fun S ↦ id '' S) _ = _ at old ⊢
    simp only [image_id,List.map_id'] at old ⊢
    rw [← a.map_attachmentImages,← b.map_attachmentImages,old]
  · exact fun e ↦ (a.coupon_boundary i e).symm.trans ((M.coupon_boundary i e).trans (b.coupon_boundary _ e))
  · have dep {x y : Fin B.surface.coupons} (e : x = y) : HEq (B.couponColor x) (B.couponColor y) := by cases e; rfl
    exact (a.coupon_color i).symm.trans ((M.coupon_color i).trans ((b.coupon_color _).trans
      (dep (congrArg (b.coupons ∘ M.coupons) (a.coupons.symm_apply_apply i).symm))))

private theorem support_eq_of_identity {G H : ColoredRibbonSurface C [] []}
    (M : ColoredMatching AmbientIsotopy.refl G H) : G.surface.support = H.surface.support := by
  have e := support_image_of_matching M
  change id '' G.surface.support = _ at e
  simpa only [image_id] using e

variable {m : ℕ} {P Q : SurgeryPair C m} (J : DiagramIsotopy P Q)

private def endpointPair : SurgeryPair C m where
  link := Q.link
  graph := J.image
  disjoint := support_eq_of_identity J.endpoint ▸ Q.disjoint

private noncomputable def ofEndpointMatch {c : Fin m → C} (q : ColoredSurgeryProjection Q c) :
    ColoredSurgeryProjection (endpointPair J) c := by
  let f := q.ambient
  have hs : f.endMap '' J.image.surface.support = q.image.surface.support := by
    rw [support_eq_of_identity J.endpoint]
    exact (support_of_replacement q.transport).symm
  let a := f.mapReplacement J.image q.image hs
  exact { q with
    image := f.mapGraph J.image q.image hs
    transport := a
    match_retained := (transportMatching f J.endpoint a q.transport).trans q.match_retained }

namespace ColoredSurgeryProjection

variable {K I : Type*} [CommRing K] [Fintype I] [BraidedCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

include J in
/-- A diagram isotopy pulls an arbitrary family of target drawings back to
a family with the same Kirby sum, allowing different endpoint ribbon charts. -/
theorem exists_kirbySum_eq_of_diagramIsotopy (F : TuraevColors K C I)
    (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    ∃ p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c), kirbySum F p = kirbySum F q := by
  let d c := ofEndpointMatch J (q c)
  obtain ⟨p,he⟩ := exists_kirbySum_eq_of_labeledSpaceIsotopy (P := P) (Q := endpointPair J)
    J.ambient J.components J.reparam J.transport J.curves_eq J.framings_eq F d
  exact ⟨p,he⟩

end ColoredSurgeryProjection
end Turaev94.KirbyCalculus
