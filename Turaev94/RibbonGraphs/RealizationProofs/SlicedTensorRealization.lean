/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedTensorMotion

/-!
# The tensor slicing represents the prescribed juxtaposition

The localized height motion carries the actual charts on both sides, their
directed bases and their ordered attachment intervals. Thus the complete
tensor slicing belongs to the juxtaposition class of the original inputs.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection HeightShift

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}

namespace HeightShift.Deformation

variable (I : Deformation) (Q : LateralPlacement G.surface (I.graph H).surface)

/-- The right height motion respects the colored juxtaposition class of the original inputs. -/
theorem ambientIsotopic_pullPlacement : AmbientIsotopic (I.pullPlacement Q).coloredSurface Q.coloredSurface := by
  let P := I.pullPlacement Q
  let K := P.coloredSurface
  let J := Q.coloredSurface
  obtain ⟨A,lo,hi⟩ := I.exists_matching_motion Q
  have band (i : Fin (G.surface.bands+H.surface.bands)) :
      EqOn (A.endpoint ∘ (K.surface.band i).param) (J.surface.band i).param unitSquare := by
    intro x hx
    change A.endpoint ((K.surface.band i).param x) = (J.surface.band i).param x
    induction i using Fin.addCases with
    | left i =>
      erw [P.leftInclusion.band i x hx,Q.leftInclusion.band i x hx]
      exact lo _ (.inl (.inl (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)))
    | right i =>
      erw [P.rightInclusion.band i x hx,Q.rightInclusion.band i x hx]
      exact hi _ (.inl (.inl (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)))
  have ann (i : Fin (G.surface.annuli+H.surface.annuli)) :
      EqOn (A.endpoint ∘ (K.surface.annulus i).param) (J.surface.annulus i).param unitSquare := by
    intro x hx
    change A.endpoint ((K.surface.annulus i).param x) = (J.surface.annulus i).param x
    induction i using Fin.addCases with
    | left i =>
      erw [P.leftInclusion.annulus i x hx,Q.leftInclusion.annulus i x hx]
      exact lo _ (.inl (.inr (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)))
    | right i =>
      erw [P.rightInclusion.annulus i x hx,Q.rightInclusion.annulus i x hx]
      exact hi _ (.inl (.inr (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)))
  have coupon (i : Fin (G.surface.coupons+H.surface.coupons)) :
      EqOn (A.endpoint ∘ (K.surface.coupon i).param) (J.surface.coupon i).param unitSquare := by
    intro x hx
    change A.endpoint ((K.surface.coupon i).param x) = (J.surface.coupon i).param x
    induction i using Fin.addCases with
    | left i =>
      erw [P.leftInclusion.coupon i x hx,Q.leftInclusion.coupon i x hx]
      exact lo _ (.inr (mem_iUnion.mpr ⟨i,x,hx,rfl⟩))
    | right i =>
      erw [P.rightInclusion.coupon i x hx,Q.rightInclusion.coupon i x hx]
      exact hi _ (.inr (mem_iUnion.mpr ⟨i,x,hx,rfl⟩))
  refine ⟨A,⟨{
    bands := Equiv.refl _,annuli := Equiv.refl _,coupons := Equiv.refl _,
    band_surface := fun i ↦ A.image_orientedSupport (fun p hp ↦ K.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨i,hp⟩)))) (band i),
    band_bases := ?_,band_color := fun _ ↦ rfl,
    annulus_surface := fun i ↦ A.image_orientedSupport (fun p hp ↦ K.surface.in_slab p (.inl (.inr (mem_iUnion.mpr ⟨i,hp⟩)))) (ann i),
    annulus_direction := ?_,annulus_color := fun _ ↦ rfl,
    coupon_surface := fun i ↦ A.image_orientedSupport (fun p hp ↦ K.surface.in_slab p (.inr (mem_iUnion.mpr ⟨i,hp⟩))) (coupon i),
    coupon_bases := fun i ↦ SmoothPatch.image_base_of_endpoint (coupon i),
    coupon_attachments := ?_,coupon_boundary := ?_,coupon_color := ?_}⟩⟩
  · intro i
    refine ⟨Equiv.refl _,?_,SmoothPatch.image_base_of_endpoint (band i)⟩
    change (K.surface.band i).start = (J.surface.band i).start
    induction i using Fin.addCases with
    | left i => exact (P.leftInclusion.start i).trans (Q.leftInclusion.start i).symm
    | right i => exact (P.rightInclusion.start i).trans (Q.rightInclusion.start i).symm
  · intro i
    have dir : (K.surface.annulus i).increasing = (J.surface.annulus i).increasing := by
      induction i using Fin.addCases with
      | left i => exact (P.leftInclusion.direction i).trans (Q.leftInclusion.direction i).symm
      | right i => exact (P.rightInclusion.direction i).trans (Q.rightInclusion.direction i).symm
    change A.endpoint '' (K.surface.annulus i).directedBoundary = (J.surface.annulus i).directedBoundary
    simp only [Annulus.directedBoundary,dir]
    exact SmoothPatch.image_base_of_endpoint (ann i) _
  · intro q e
    change (K.surface.attachmentImages q e).map _ = J.surface.attachmentImages q e
    simp only [RibbonSurface.attachmentImages,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    dsimp only [Function.comp_apply]
    erw [image_image]
    apply image_congr
    intro x hx
    apply coupon q
    exact ⟨⟨(K.surface.interval q e i).left_pos.le.trans hx.1,hx.2.trans (K.surface.interval q e i).right_lt_one.le⟩,
      by cases e <;> norm_num [Base.coordinate]⟩
  · intro i e
    change K.surface.couponBoundary K.bandColor i e = J.surface.couponBoundary J.bandColor i e
    induction i using Fin.addCases with
    | left i => exact (P.leftInclusion.boundary i e).symm.trans (Q.leftInclusion.boundary i e)
    | right i =>
      exact (P.rightInclusion.boundary i e).symm.trans
        (((I.matching_mapColoredSurface H I.collared).coupon_boundary i e).trans (Q.rightInclusion.boundary i e))
  · intro i
    change HEq (K.couponColor i) (J.couponColor i)
    induction i using Fin.addCases with
    | left i => exact (P.leftInclusion.color i).symm.trans (Q.leftInclusion.color i)
    | right i => exact (P.rightInclusion.color i).symm.trans (Q.rightInclusion.color i)

end HeightShift.Deformation

variable {D : StandardProjection G} {E : StandardProjection H}

/-- The complete slicing of the prescribed tensor class uses only coupon-free word relations. -/
theorem StandardProjection.SlicedProjection.exists_sliced_juxtaposition (d : SlicedProjection D) (e : SlicedProjection E) :
    ∃ (K : ColoredRibbonSurface C (s++u) (t++v)) (P : StandardProjection K) (n : SlicedProjection P),
      K.isotopyClass = (G.juxtapose H).isotopyClass ∧ WordEquiv false n.readWord (d.readWord.tensor e.readWord) := by
  obtain ⟨I,K,P,n,_,⟨T⟩,hn⟩ := d.exists_tensor e
  let Q := T.placement
  have h := (I.ambientIsotopic_pullPlacement Q).isotopyClass_eq
  exact ⟨K,P,n,(IsJuxtaposition.isotopyClass_eq ⟨T⟩ ⟨Q.juxtaposition⟩).trans
    (h.symm.trans (IsJuxtaposition.isotopyClass_eq ⟨(I.pullPlacement Q).juxtaposition⟩ (G.isJuxtaposition_juxtapose H))),hn⟩

/-- Supply the sliced realization required by the tensor characterization for
every placement of the original pair. -/
theorem IsJuxtaposition.realizes_tensor_of_slicings {K : ColoredRibbonSurface C (s++u) (t++v)}
    (hK : IsJuxtaposition G H K) (d : SlicedProjection D) (e : SlicedProjection E)
    {f : RibbonWord s t} {g : RibbonWord u v} (hf : WordEquiv true d.readWord f) (hg : WordEquiv true e.readWord g) :
    (f.tensor g).Realizes K.isotopyClass := by
  obtain ⟨J,P,n,h,hn⟩ := d.exists_sliced_juxtaposition e
  exact ⟨J,P,n,h.trans (IsJuxtaposition.isotopyClass_eq (G.isJuxtaposition_juxtapose H) hK),hn.allow_coupons.trans (.tensor hf hg)⟩

theorem IsJuxtaposition.realizes_tensor_iff_of_slicings {K : ColoredRibbonSurface C (s++u) (t++v)}
    (hK : IsJuxtaposition G H K) (d : SlicedProjection D) (e : SlicedProjection E)
    {f : RibbonWord s t} {g : RibbonWord u v} (hf : WordEquiv true d.readWord f) (hg : WordEquiv true e.readWord g)
    (k : RibbonGraphHom C (s++u) (t++v))
    (sound : ∀ {M N : ColoredRibbonSurface C (s++u) (t++v)} {P : StandardProjection M} {Q : StandardProjection N}
      (p : SlicedProjection P) (q : SlicedProjection Q), WordEquiv true p.readWord q.readWord → p.realization = q.realization) :
    (f.tensor g).Realizes k ↔ ∃ J, IsJuxtaposition G H J ∧ J.isotopyClass = k :=
  hK.realizes_tensor_iff (hK.realizes_tensor_of_slicings d e hf hg) k sound

end

end Turaev94.RibbonGraphs
