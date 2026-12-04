/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Turaev94.RibbonGraphs.RealizationProofs.OrientedTransport
import Turaev94.KirbyCalculus.InvarianceProofs.ClosedGraphTransport

/-!
# Transporting closed ribbon charts in Euclidean space

The intermediate motion of a surgery pair takes place in three-space. When
its endpoint has the support of a closed slab graph, the transported charts
again form a slab graph, with the original colors, directions and incidence.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.SpaceIsotopy

open CategoryTheory RibbonGraphs Set Function
open scoped ContDiff

noncomputable section

private def atTime (J : SpaceIsotopy) (t : ℝ) (p : Space) := J.forward (t,p)
private theorem smooth_atTime (J : SpaceIsotopy) (t : ℝ) : ContDiff ℝ ∞ (J.atTime t) :=
  J.smooth.comp (contDiff_const.prodMk contDiff_id)
private abbrev endMap (J : SpaceIsotopy) := J.atTime 1
private def invMap (J : SpaceIsotopy) (p : Space) := J.backward (1,p)
private theorem invert (J : SpaceIsotopy) : LeftInverse J.invMap J.endMap :=
  J.left_inv 1 ⟨zero_le_one,le_rfl⟩

private theorem leftInv_deriv {f g : Space → Space} (sf : Differentiable ℝ f) (sg : Differentiable ℝ g)
    (inv : LeftInverse g f) (p : Space) : LeftInverse (fderiv ℝ g (f p)) (fderiv ℝ f p) := by
  have e : g ∘ f = id := funext inv
  have d := congrArg (fun k ↦ fderiv ℝ k p) e
  rw [fderiv_comp p (sg _) (sf _),fderiv_id] at d
  exact fun v ↦ DFunLike.congr_fun d v

private theorem det_pos (J : SpaceIsotopy) (p : Space) : 0 < spaceDet (fderiv ℝ J.endMap p) := by
  let D (t : ℝ) := fderiv ℝ (J.atTime t) p
  have dc : Continuous D := (ContDiff.fderiv (f := J.atTime) (n := 0) J.smooth contDiff_const (by decide)).continuous
  have cont : Continuous (fun t ↦ spaceDet (D t)) := by
    have hv (w : Space) : Continuous (fun t ↦ D t w) := dc.clm_apply continuous_const
    unfold spaceDet orientedVolume
    fun_prop (disch := assumption)
  have start : J.atTime 0 = id := funext J.start
  have s : spaceDet (D 0) = 1 := by simp [D,start,spaceDet,orientedVolume]
  by_contra! hn
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn
    (show 0 ∈ Icc (spaceDet (D 1)) (spaceDet (D 0)) from ⟨hn,s ▸ zero_le_one⟩)
  let g (x : Space) := J.backward (t,x)
  have sg : ContDiff ℝ ∞ g := J.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have inv := leftInv_deriv ((J.smooth_atTime t).differentiable (by simp)) (sg.differentiable (by simp)) (J.left_inv t ht) p
  have v := orientedVolume_map (fderiv ℝ g (J.atTime t p)) (D t (1,0,0)) (D t (0,1,0)) (D t (0,0,1))
  rw [inv _,inv _,inv _] at v
  change orientedVolume _ _ _ = _ * spaceDet (D t) at v
  norm_num [zero,orientedVolume] at v

private theorem deriv_bij (J : SpaceIsotopy) (p : Space) : Bijective (fderiv ℝ J.endMap p) := by
  have sg : ContDiff ℝ ∞ J.invMap := J.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have inj := (leftInv_deriv ((J.smooth_atTime 1).differentiable (by simp))
    (sg.differentiable (by simp)) J.invert p).injective
  exact ⟨inj,LinearMap.surjective_of_injective (f := (fderiv ℝ J.endMap p).toLinearMap) inj⟩

private def mapPatch (J : SpaceIsotopy) (P : SmoothPatch) : SmoothPatch where
  param := J.endMap ∘ P.param
  smooth := (J.smooth_atTime _).comp P.smooth
  immersion x hx := by
    rw [fderiv_comp x ((J.smooth_atTime _).differentiable (by simp) _) (P.smooth.differentiable (by simp) _)]
    exact (J.deriv_bij _).injective.comp (P.immersion x hx)

private theorem image_oriented (J : SpaceIsotopy) {P Q : SmoothPatch}
    (he : ∀ u ∈ unitSquare, Q.param u = J.endMap (P.param u)) :
    tangentMap J.endMap '' P.orientedSupport = Q.orientedSupport :=
  SmoothPatch.image_orientedSupport ((J.smooth_atTime _).differentiable (by simp)) (fun _ h ↦ (he _ h).symm)
    (fun x _ ↦ J.det_pos x) (fun x _ ↦ (J.deriv_bij x).surjective)

private def mapRectangle (J : SpaceIsotopy) (B : Rectangle) : Rectangle where
  toSmoothPatch := J.mapPatch B.toSmoothPatch
  embedding := fun _ hu _ hv he ↦ B.embedding hu hv (J.invert.injective he)

private def mapPieces (J : SpaceIsotopy) (S : RibbonSurface 0 0) : RibbonPieces where
  bands := S.bands
  coupons := S.coupons
  annuli := S.annuli
  band b := ⟨J.mapRectangle (S.band b).toRectangle,(S.band b).start⟩
  coupon q := ⟨J.mapRectangle (S.coupon q).toRectangle⟩
  annulus a := {
    toSmoothPatch := J.mapPatch (S.annulus a).toSmoothPatch
    increasing := (S.annulus a).increasing
    periodic t ht u := congrArg J.endMap ((S.annulus a).periodic t ht u)
    embedding := fun _ hu _ hv e ↦ (S.annulus a).embedding hu hv (J.invert.injective e) }

private theorem mapPieces_support (J : SpaceIsotopy) (S : RibbonSurface 0 0) :
    (J.mapPieces S).support = J.endMap '' S.support := by
  simp only [RibbonPieces.support,image_union,image_iUnion,mapPieces,mapRectangle,mapPatch,SmoothPatch.support,image_image,comp_def]

private theorem map_base (J : SpaceIsotopy) (B : SmoothPatch) (e : Base) :
    (J.mapPatch B).base e = J.endMap '' B.base e := (image_image J.endMap (fun x ↦ B.param (x,e.coordinate)) (Icc 0 1)).symm

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  (J : SpaceIsotopy) (G H : ColoredRibbonSurface C [] [])

private def mapSurface (hSupport : J.endMap '' G.surface.support = H.surface.support) : RibbonSurface 0 0 := by
  let S := G.surface
  let B := J.mapPieces S
  have target : B.support = H.surface.support := (J.mapPieces_support S).trans hSupport
  have disj {A B : Set Space} (h : Disjoint A B) : Disjoint (J.endMap '' A) (J.endMap '' B) :=
    Set.disjoint_left.mpr fun _ ⟨x,hx,e⟩ ⟨y,hy,f⟩ ↦ Set.disjoint_left.mp h hx (J.invert.injective (f.trans e.symm) ▸ hy)
  refine {
    toRibbonPieces := B
    arity := S.arity
    ends := S.ends
    interval := S.interval
    ordered := S.ordered
    base_eq := ?_
    disjoint_bands := fun i j ne ↦ ?_
    disjoint_annuli := fun i j ne ↦ ?_
    disjoint_coupons := fun i j ne ↦ ?_
    band_annulus := fun b a ↦ ?_
    coupon_annulus := fun q a ↦ ?_
    band_coupon := ?_
    in_slab := target ▸ H.surface.in_slab
    smooth_seams := target ▸ H.surface.smooth_seams
    orientation := ?_
    collars := target ▸ H.surface.collars }
  · intro b e
    refine (J.map_base (S.band b).toSmoothPatch e).trans ?_
    split
    next i _ => exact i.elim0
    next i _ => exact i.elim0
    next q side i hp =>
      change S.ends (b,e) = Port.coupon q side i at hp
      have base := S.base_eq b e
      rw [hp] at base
      exact (congrArg (J.endMap '' ·) base).trans (image_image ..)
  · simpa only [B,mapPieces,mapRectangle,mapPatch,SmoothPatch.support,image_image,comp_def] using disj (S.disjoint_bands ne)
  · simpa only [B,mapPieces,mapRectangle,mapPatch,SmoothPatch.support,image_image,comp_def] using disj (S.disjoint_annuli ne)
  · simpa only [B,mapPieces,mapRectangle,mapPatch,SmoothPatch.support,image_image,comp_def] using disj (S.disjoint_coupons ne)
  · simpa only [B,mapPieces,mapRectangle,mapPatch,SmoothPatch.support,image_image,comp_def] using disj (S.band_annulus b a)
  · simpa only [B,mapPieces,mapRectangle,mapPatch,SmoothPatch.support,image_image,comp_def] using disj (S.coupon_annulus q a)
  · intro b q p
    change p ∈ (J.mapPatch _).support ∩ (J.mapPatch _).support ↔
      ∃ e side i, S.ends (b,e) = .coupon q side i ∧ p ∈ (J.mapPatch _).base e
    have supp (A : SmoothPatch) : (J.mapPatch A).support = J.endMap '' A.support := (image_image J.endMap A.param unitSquare).symm
    simp only [supp,map_base,← image_inter J.invert.injective]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨e,s,i,hi,hb⟩ := (S.band_coupon b q x).mp hx
      exact ⟨e,s,i,hi,mem_image_of_mem _ hb⟩
    · rintro ⟨e,s,i,hi,x,hb,rfl⟩
      exact mem_image_of_mem _ ((S.band_coupon b q x).mpr ⟨e,s,i,hi,hb⟩)
  · obtain ⟨v,hv,vb,va,vq,_⟩ := S.orientation
    let w (p : Space) := fderiv ℝ J.endMap (J.invMap p) (v (J.invMap p))
    have inv : MapsTo J.invMap B.support S.support := by
      rw [J.mapPieces_support]
      rintro _ ⟨x,hx,rfl⟩
      rwa [J.invert x]
    have sg : ContDiff ℝ ∞ J.invMap := J.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have pos (A : SmoothPatch) (h : A.positivelyOriented v) : (J.mapPatch A).positivelyOriented w := by
      intro u hu
      change 0 < orientedVolume (fderiv ℝ (J.endMap ∘ A.param) u _) (fderiv ℝ (J.endMap ∘ A.param) u _) (w (J.endMap (A.param u)))
      rw [fderiv_comp u ((J.smooth_atTime _).differentiable (by simp) _) (A.smooth.differentiable (by simp) _)]
      simp only [ContinuousLinearMap.comp_apply,w,J.invert _,orientedVolume_map]
      exact mul_pos (J.det_pos _) (h u hu)
    exact ⟨w,(((J.smooth_atTime 1).continuous_fderiv (by simp)).comp sg.continuous).continuousOn.clm_apply
      (hv.comp sg.continuous.continuousOn inv),fun b ↦ pos _ (vb b),fun a ↦ pos _ (va a),fun q ↦ pos _ (vq q),
      fun p hp bd ↦ (bd.elim (H.surface.height_mem_Ioo_of_closed (target ▸ hp)).1.ne' (H.surface.height_mem_Ioo_of_closed (target ▸ hp)).2.ne).elim⟩

private def mapGraph (hs : J.endMap '' G.surface.support = H.surface.support) : ColoredRibbonSurface C [] [] where
  surface := J.mapSurface G H hs
  bandColor := G.bandColor
  annulusColor := G.annulusColor
  input_colors i := i.elim0
  output_colors i := i.elim0
  couponColor := G.couponColor

private def mapReplacement (he : J.endMap '' G.surface.support = H.surface.support) : ColoredReplacement (fun x y ↦ y = J.endMap x) G (J.mapGraph G H he) where
  bands := Equiv.refl _
  annuli := Equiv.refl _
  coupons := Equiv.refl _
  band_patch _ _ _ := rfl
  band_direction _ := rfl
  band_color _ := rfl
  annulus_patch _ _ _ := rfl
  annulus_direction _ := rfl
  annulus_color _ := rfl
  coupon_patch _ _ _ := rfl
  coupon_boundary _ e := by cases e <;> rfl
  coupon_color _ := HEq.rfl

end
end Turaev94.KirbyCalculus.SpaceIsotopy
