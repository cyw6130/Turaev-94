/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy

/-!
# Underlying supports of an endpoint matching

The positive transverse half-spaces project onto the entire patch. Hence
matching the oriented pieces also transports the support of the graph.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

theorem SmoothPatch.image_fst_orientedSupport (P : SmoothPatch) {v : Space → Space}
    (hv : P.positivelyOriented v) : Prod.fst '' P.orientedSupport = P.support := by
  ext x
  constructor
  · rintro ⟨_,⟨p,hp,he,_⟩,rfl⟩
    exact ⟨p,hp,he⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(P.param p,v (P.param p)),⟨p,hp,rfl,hv p hp⟩,rfl⟩

theorem AmbientIsotopy.image_support_of_oriented (I : AmbientIsotopy) {P Q : SmoothPatch}
    {v w : Space → Space} (hP : P.positivelyOriented v) (hQ : Q.positivelyOriented w)
    (h : I.tangentEndpoint '' P.orientedSupport = Q.orientedSupport) :
    I.endpoint '' P.support = Q.support := by
  rw [← P.image_fst_orientedSupport hP, ← Q.image_fst_orientedSupport hQ, ← h, image_image, image_image]
  rfl

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s : List (SignedColor C)} {I : AmbientIsotopy} {G H : ColoredRibbonSurface C r s}

/-- The endpoint of a colored matching takes the union of all pieces onto the target support. -/
theorem ColoredMatching.image_support (h : ColoredMatching I G H) :
    I.endpoint '' G.surface.support = H.surface.support := by
  obtain ⟨_,_,gb,ga,gq,_⟩ := G.surface.orientation
  obtain ⟨_,_,hb,ha,hq,_⟩ := H.surface.orientation
  have union_image {ι κ : Type} (e : ι ≃ κ) (A : ι → Set Space) (B : κ → Set Space)
      (he : ∀ i, I.endpoint '' A i = B (e i)) : I.endpoint '' (⋃ i, A i) = ⋃ j, B j := by
    rw [image_iUnion]
    simpa only [he] using (e.surjective.iUnion_comp B)
  simp only [RibbonPieces.support, image_union]
  rw [union_image h.bands _ (fun i ↦ (H.surface.band i).support) (fun b ↦ I.image_support_of_oriented (gb b) (hb _) (h.band_surface b)),
    union_image h.annuli _ (fun i ↦ (H.surface.annulus i).support) (fun a ↦ I.image_support_of_oriented (ga a) (ha _) (h.annulus_surface a)),
    union_image h.coupons _ (fun i ↦ (H.surface.coupon i).support) (fun q ↦ I.image_support_of_oriented (gq q) (hq _) (h.coupon_surface q))]

end Turaev94.RibbonGraphs

