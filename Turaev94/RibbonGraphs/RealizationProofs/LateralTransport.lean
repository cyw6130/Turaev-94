/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.OrientedTransport
public import Turaev94.RibbonGraphs.RealizationProofs.PlacementIsotopy

/-!
# Transport of one side of a colored juxtaposition

A terminal map which agrees locally with the difference of the two placements carries the
corresponding band, annulus and coupon data. The same map carries every individual attachment
interval, retaining its position in the list along the coupon base.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.LateralInclusion

open CategoryTheory Set Filter
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
  {J K : ColoredRibbonSurface C u v} {a b : ℝ → ℝ}
  {i j k i' j' k'}
  (X : LateralInclusion G J a i j k) (Y : LateralInclusion G K b i' j' k')
  {I : AmbientIsotopy} (h : ∀ p ∈ G.surface.support,
    I.endpoint =ᶠ[𝓝 (lateralShift a p)] lateralShift (b-a))


include h in
private theorem move_point {p : Space} (hp : p ∈ G.surface.support) :
    I.endpoint (lateralShift a p) = lateralShift b p := by
  rw [(h p hp).eq_of_nhds]
  simp [lateralShift]

include h in
private theorem patch_transport {P Q R : SmoothPatch} (hs : P.support ⊆ G.surface.support)
    (hx : ∀ p ∈ unitSquare, Q.param p = lateralShift a (P.param p))
    (hy : ∀ p ∈ unitSquare, R.param p = lateralShift b (P.param p)) :
    I.tangentEndpoint '' Q.orientedSupport = R.orientedSupport ∧
    ∀ e, I.endpoint '' Q.base e = R.base e := by
  have he : EqOn (I.endpoint ∘ Q.param) R.param unitSquare := by
    intro p hp
    change I.endpoint (Q.param p) = R.param p
    rw [hx p hp, hy p hp]
    exact move_point h (hs ⟨p,hp,rfl⟩)
  refine ⟨I.image_orientedSupport ?_ he,SmoothPatch.image_base_of_endpoint he⟩
  rintro _ ⟨p,hp,rfl⟩
  rw [hx p hp]
  exact G.surface.in_slab (P.param p) (hs ⟨p,hp,rfl⟩)

include X Y h in
theorem transport_band_of_shift (l : Fin G.surface.bands) :
    I.tangentEndpoint '' (J.surface.band (i l)).orientedSupport =
      (K.surface.band (i' l)).orientedSupport ∧
    (∃ e : Base ≃ Base, e (J.surface.band (i l)).start = (K.surface.band (i' l)).start ∧
      ∀ d, I.endpoint '' (J.surface.band (i l)).base d = (K.surface.band (i' l)).base (e d)) ∧
    J.bandColor (i l) = K.bandColor (i' l) := by
  obtain ⟨hor, hb⟩ := patch_transport h (P := (G.surface.band l).toSmoothPatch)
    (Q := (J.surface.band (i l)).toSmoothPatch) (R := (K.surface.band (i' l)).toSmoothPatch)
    (fun _ hp ↦ Or.inl (Or.inl (mem_iUnion.mpr ⟨l,hp⟩))) (X.band l) (Y.band l)
  exact ⟨hor, ⟨Equiv.refl _, (X.start l).trans (Y.start l).symm, hb⟩,
    (X.band_color l).trans (Y.band_color l).symm⟩

include X Y h in
theorem transport_annulus_of_shift (l : Fin G.surface.annuli) :
    I.tangentEndpoint '' (J.surface.annulus (j l)).orientedSupport =
      (K.surface.annulus (j' l)).orientedSupport ∧
    I.endpoint '' (J.surface.annulus (j l)).directedBoundary =
      (K.surface.annulus (j' l)).directedBoundary ∧ J.annulusColor (j l) = K.annulusColor (j' l) := by
  obtain ⟨hor, hb⟩ := patch_transport h (P := (G.surface.annulus l).toSmoothPatch)
    (Q := (J.surface.annulus (j l)).toSmoothPatch) (R := (K.surface.annulus (j' l)).toSmoothPatch)
    (fun _ hp ↦ Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hp⟩))) (X.annulus l) (Y.annulus l)
  refine ⟨hor, ?_, (X.annulus_color l).trans (Y.annulus_color l).symm⟩
  simp only [Annulus.directedBoundary,X.direction,Y.direction]
  exact hb _

include X Y h in
theorem transport_coupon_of_shift (l : Fin G.surface.coupons) :
    I.tangentEndpoint '' (J.surface.coupon (k l)).orientedSupport =
      (K.surface.coupon (k' l)).orientedSupport ∧
    (∀ e, I.endpoint '' (J.surface.coupon (k l)).base e = (K.surface.coupon (k' l)).base e) ∧
    (∀ e, (J.surface.attachmentImages (k l) e).map (I.endpoint '' ·) =
      K.surface.attachmentImages (k' l) e) ∧
    (∀ e, J.surface.couponBoundary J.bandColor (k l) e =
      K.surface.couponBoundary K.bandColor (k' l) e) ∧ HEq (J.couponColor (k l)) (K.couponColor (k' l)) := by
  obtain ⟨hor, hb⟩ := patch_transport h (P := (G.surface.coupon l).toSmoothPatch)
    (Q := (J.surface.coupon (k l)).toSmoothPatch) (R := (K.surface.coupon (k' l)).toSmoothPatch)
    (fun _ hp ↦ Or.inr (mem_iUnion.mpr ⟨l,hp⟩)) (X.coupon l) (Y.coupon l)
  refine ⟨hor, hb, ?_, fun e ↦ (X.boundary l e).symm.trans (Y.boundary l e),
    (X.color l).symm.trans (Y.color l)⟩
  intro e
  rw [← X.attachments, ← Y.attachments, List.map_map]
  apply List.map_congr_left
  intro S hs
  obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hs
  change I.endpoint '' (lateralShift a '' _) = lateralShift b '' _
  rw [image_image]
  apply image_congr
  rintro _ ⟨x,hx,rfl⟩
  apply move_point h
  apply Or.inr
  apply mem_iUnion.mpr
  refine ⟨l,(G.surface.coupon l).base_subset_support e ⟨x,?_,rfl⟩⟩
  exact ⟨(G.surface.interval l e d).left_pos.le.trans hx.1, hx.2.trans (G.surface.interval l e d).right_lt_one.le⟩

end Turaev94.RibbonGraphs.LateralInclusion
