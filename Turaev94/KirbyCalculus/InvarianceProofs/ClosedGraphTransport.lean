/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Turaev94.KirbyCalculus.InvarianceProofs.SlabExtension
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parametrized transport of a closed colored graph

An ambient matching permits changing the charts on the endpoint image. To
obtain the transport field of a surgery projection, first keep the original
charts and move every one by the same map. Then compare the image with the
chosen target charts at the identity.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function
open scoped ContDiff

noncomputable section

/-- Determinant in the fixed right-handed ambient coordinates. -/
private def jacobian (A : Space →L[ℝ] Space) : ℝ :=
  orientedVolume (A (1,0,0)) (A (0,1,0)) (A (0,0,1))

private theorem volume_map (A : Space →L[ℝ] Space) (x y z : Space) :
    orientedVolume (A x) (A y) (A z) = jacobian A * orientedVolume x y z := by
  have decomp (v : Space) : A v = v.1 • A (1,0,0) + v.2.1 • A (0,1,0) + v.2.2 • A (0,0,1) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    exact congrArg A (by ext <;> simp)
  rw [decomp x,decomp y,decomp z]
  dsimp [jacobian,orientedVolume]
  ring

private theorem uniqueDiffOn_slab : UniqueDiffOn ℝ slab := by
  have he : slab = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc 0 1) := by ext; simp [slab]
  rw [he]
  exact UniqueDiffOn.prod uniqueDiffOn_univ (UniqueDiffOn.prod uniqueDiffOn_univ uniqueDiffOn_Icc_zero_one)

private theorem contDiff_endpoint (I : AmbientIsotopy) : ContDiff ℝ ∞ I.endpoint :=
  I.smooth.comp (contDiff_const.prodMk contDiff_id)

private theorem endpoint_mapsTo (I : AmbientIsotopy) : MapsTo I.endpoint slab slab :=
  I.maps_slab 1 ⟨zero_le_one,le_rfl⟩

private theorem leftInverse_fderiv_endpoint (I : AmbientIsotopy) {x : Space} (hx : x ∈ slab) :
    LeftInverse (fderiv ℝ I.symm.endpoint (I.endpoint x)) (fderiv ℝ I.endpoint x) :=
  fun v ↦ congrArg Prod.snd (I.leftInvOn_tangentEndpoint (x := (x,v)) hx)

private theorem jacobian_endpoint_pos (I : AmbientIsotopy) {x : Space} (hx : x ∈ slab) :
    0 < jacobian (fderiv ℝ I.endpoint x) := by
  let f (t : ℝ) (y : Space) := I.forward (t,y)
  let g (t : ℝ) (y : Space) := I.backward (t,y)
  let D t := fderiv ℝ (f t) x
  have sm (t) : ContDiff ℝ ∞ (f t) := I.smooth.comp (contDiff_const.prodMk contDiff_id)
  have sg (t) : ContDiff ℝ ∞ (g t) := I.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have hc : Continuous D :=
    (ContDiff.fderiv (f := f) (n := 0) I.smooth contDiff_const (by decide)).continuous
  have hv (v : Space) : Continuous (fun t ↦ D t v) := hc.clm_apply continuous_const
  have vol : Continuous (fun t ↦ jacobian (D t)) := by
    unfold jacobian orientedVolume
    fun_prop (disch := assumption)
  have eqDeriv {F : Space → Space} (df : DifferentiableAt ℝ F x) (he : EqOn F id slab) :
      fderiv ℝ F x = ContinuousLinearMap.id ℝ Space := by
    have d := fderivWithin_congr' (𝕜 := ℝ) he hx
    rwa [fderivWithin_eq_fderiv (uniqueDiffOn_slab x hx) df,
      fderivWithin_eq_fderiv (uniqueDiffOn_slab x hx) differentiableAt_id, fderiv_id] at d
  have start : jacobian (D 0) = 1 := by
    rw [show D 0 = _ from eqDeriv ((sm 0).differentiable (by decide) x) I.start]
    norm_num [jacobian,orientedVolume]
  have ne (t) (ht : t ∈ Icc (0 : ℝ) 1) : jacobian (D t) ≠ 0 := by
    let B := fderiv ℝ (g t) (f t x)
    have si := (sg t).differentiable (by decide) (f t x)
    have sf := (sm t).differentiable (by decide) x
    have h := eqDeriv (si.comp x sf) (show EqOn (g t ∘ f t) id slab from I.left_inv t ht)
    rw [fderiv_comp x si sf] at h
    have inv (v : Space) : B (D t v) = v := DFunLike.congr_fun h v
    have prod := volume_map B (D t (1,0,0)) (D t (0,1,0)) (D t (0,0,1))
    rw [inv,inv,inv] at prod
    change _ = _ * jacobian (D t) at prod
    intro zero
    norm_num [zero,orientedVolume] at prod
  by_contra! h
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (zero_le_one' ℝ) vol.continuousOn
    (show 0 ∈ Icc (jacobian (D 1)) (jacobian (D 0)) from ⟨h,by rw [start]; norm_num⟩)
  exact ne t ht eq



/-- The same parameter square moved by an ambient isotopy. -/
private def moved (P : SmoothPatch) (I : AmbientIsotopy) (hs : P.support ⊆ slab) : SmoothPatch where
  param := I.endpoint ∘ P.param
  smooth := (contDiff_endpoint I).comp P.smooth
  immersion x hx := by
    rw [fderiv_comp x (I.differentiable_endpoint _) (P.smooth.differentiable (by decide) _)]
    exact (leftInverse_fderiv_endpoint I (hs (mem_image_of_mem P.param hx))).injective.comp (P.immersion _ hx)

private theorem moved_support (P : SmoothPatch) (I : AmbientIsotopy) (hs : P.support ⊆ slab) :
    (moved P I hs).support = I.endpoint '' P.support := (image_image I.endpoint P.param unitSquare).symm

private theorem moved_base (P : SmoothPatch) (I : AmbientIsotopy) (hs : P.support ⊆ slab) (e : Base) :
    (moved P I hs).base e = I.endpoint '' P.base e :=
  (image_image I.endpoint (fun x ↦ P.param (x,e.coordinate)) (Icc 0 1)).symm

private theorem moved_volume (P : SmoothPatch) (I : AmbientIsotopy) (p : ℝ × ℝ) (v : Space) :
    orientedVolume (fderiv ℝ (I.endpoint ∘ P.param) p (1,0))
      (fderiv ℝ (I.endpoint ∘ P.param) p (0,1)) (fderiv ℝ I.endpoint (P.param p) v) =
    jacobian (fderiv ℝ I.endpoint (P.param p)) *
      orientedVolume (fderiv ℝ P.param p (1,0)) (fderiv ℝ P.param p (0,1)) v := by
  rw [fderiv_comp p (I.differentiable_endpoint _) (P.smooth.differentiable (by decide) _)]
  exact volume_map ..

private theorem moved_orientedSupport (P : SmoothPatch) (I : AmbientIsotopy) (hs : P.support ⊆ slab) :
    I.tangentEndpoint '' P.orientedSupport = (moved P I hs).orientedSupport := by
  ext ⟨x,v⟩
  constructor
  · rintro ⟨⟨y,w⟩,⟨p,hp,rfl,pos⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨p,hp,rfl,(moved_volume P I p w).symm ▸ mul_pos
      (jacobian_endpoint_pos I (hs (mem_image_of_mem P.param hp))) pos⟩
  · rintro ⟨p,hp,he,pos⟩
    change I.endpoint (P.param p) = x at he
    subst x
    let u := P.param p
    let w := fderiv ℝ I.symm.endpoint (I.endpoint u) v
    have hu : u ∈ slab := hs (mem_image_of_mem _ hp)
    have inv := leftInverse_fderiv_endpoint I.symm (endpoint_mapsTo I hu) v
    have hw : fderiv ℝ I.endpoint u w = v := by
      change fderiv ℝ I.endpoint (I.symm.endpoint (I.endpoint u)) w = v at inv
      rwa [I.leftInvOn_endpoint hu] at inv
    refine ⟨(u,w),⟨p,hp,rfl,?_⟩,Prod.ext rfl hw⟩
    change 0 < orientedVolume (fderiv ℝ (I.endpoint ∘ P.param) p _) (fderiv ℝ (I.endpoint ∘ P.param) p _) v at pos
    rw [← hw,moved_volume] at pos
    exact pos_of_mul_pos_right pos (jacobian_endpoint_pos I hu).le

private theorem project_orientedSupport (B : SmoothPatch) {v : Space → Space}
    (h : B.positivelyOriented v) : Prod.fst '' B.orientedSupport = B.support := by
  ext x
  constructor
  · rintro ⟨⟨y,w⟩,⟨u,hu,eq,_⟩,rfl⟩
    exact ⟨u,hu,eq⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(_,v (B.param u)),⟨u,hu,rfl,h u hu⟩,rfl⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {G H : ColoredRibbonSurface C [] []} {I : AmbientIsotopy}

private theorem support_image_of_matching (M : ColoredMatching I G H) :
    I.endpoint '' G.surface.support = H.surface.support := by
  obtain ⟨v,_,vb,va,vq,_⟩ := G.surface.orientation
  obtain ⟨w,_,wb,wa,wq,_⟩ := H.surface.orientation
  have patch {A B : SmoothPatch} (ha : A.positivelyOriented v) (hb : B.positivelyOriented w)
      (eq : I.tangentEndpoint '' A.orientedSupport = B.orientedSupport) :
      I.endpoint '' A.support = B.support := by
    rw [← project_orientedSupport _ ha, ← project_orientedSupport _ hb, ← eq,image_image,image_image]
    rfl
  have family {α β : Type} (e : α ≃ β) (a : α → Set Space) (b : β → Set Space)
      (eq : ∀ i, I.endpoint '' a i = b (e i)) :
      I.endpoint '' (⋃ i, a i) = ⋃ j, b j := by
    simp only [image_iUnion,eq]
    exact e.surjective.iUnion_comp b
  exact (image_union ..).trans (congrArg₂ (· ∪ ·)
    ((image_union ..).trans (congrArg₂ (· ∪ ·)
      (family M.bands _ _ (fun i ↦ patch (vb i) (wb _) (M.band_surface i)))
      (family M.annuli _ _ (fun i ↦ patch (va i) (wa _) (M.annulus_surface i)))))
    (family M.coupons _ _ (fun i ↦ patch (vq i) (wq _) (M.coupon_surface i))))

private def moveRectangle (B : Rectangle) (I : AmbientIsotopy) (hs : B.support ⊆ slab) :
    Rectangle where
  toSmoothPatch := moved B.toSmoothPatch I hs
  embedding u hu v hv eq := B.embedding hu hv
    (I.leftInvOn_endpoint.injOn (hs ⟨u,hu,rfl⟩) (hs ⟨v,hv,rfl⟩) eq)

private def movePieces (S : RibbonSurface 0 0) (I : AmbientIsotopy) : RibbonPieces where
  bands := S.bands
  coupons := S.coupons
  annuli := S.annuli
  band b := ⟨moveRectangle (S.band b).toRectangle I (fun _ hp ↦ S.in_slab _ (S.band_subset b hp)),
    (S.band b).start⟩
  coupon q := ⟨moveRectangle (S.coupon q).toRectangle I (fun _ hp ↦ S.in_slab _ (S.coupon_subset q hp))⟩
  annulus a := {
    toSmoothPatch := moved (S.annulus a).toSmoothPatch I (fun _ hp ↦ S.in_slab _ (S.annulus_subset a hp))
    increasing := (S.annulus a).increasing
    periodic t ht u := congrArg I.endpoint ((S.annulus a).periodic t ht u)
    embedding := fun u hu v hv e ↦ (S.annulus a).embedding hu hv (I.leftInvOn_endpoint.injOn
      (S.in_slab _ (S.annulus_subset a ⟨u,⟨Ico_subset_Icc_self hu.1,hu.2⟩,rfl⟩))
      (S.in_slab _ (S.annulus_subset a ⟨v,⟨Ico_subset_Icc_self hv.1,hv.2⟩,rfl⟩)) e) }

private theorem movePieces_support (S : RibbonSurface 0 0) (I : AmbientIsotopy) :
    (movePieces S I).support = I.endpoint '' S.support := by
  simp only [RibbonPieces.support,image_union,image_iUnion,movePieces,moveRectangle,
    moved,SmoothPatch.support,image_image]
  rfl

private def imageSurface (M : ColoredMatching I G H) : RibbonSurface 0 0 := by
  let S := G.surface
  let J := movePieces S I
  have target : J.support = H.surface.support :=
    (movePieces_support S I).trans (support_image_of_matching M)
  have slabG {p} (hp : p ∈ S.support) : p ∈ slab := S.in_slab p hp
  have bs (b : Fin S.bands) : (S.band b).support ⊆ slab := fun _ h ↦ slabG (S.band_subset b h)
  have qs (q : Fin S.coupons) : (S.coupon q).support ⊆ slab := fun _ h ↦ slabG (S.coupon_subset q h)
  have disj {A B : Set Space} (hA : A ⊆ S.support) (hB : B ⊆ S.support) (d : Disjoint A B) :
      Disjoint (I.endpoint '' A) (I.endpoint '' B) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp d hx (I.leftInvOn_endpoint.injOn (slabG (hB hy)) (slabG (hA hx)) eq ▸ hy)
  refine {
    toRibbonPieces := J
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
    change Fin S.bands at b
    refine (moved_base (S.band b).toSmoothPatch I (bs b) e).trans ?_
    split
    next i _ => exact i.elim0
    next i _ => exact i.elim0
    next q side i he =>
      change Fin S.coupons at q
      change S.ends (b,e) = Port.coupon q side i at he
      have base := S.base_eq b e
      rw [he] at base
      exact (congrArg (I.endpoint '' ·) base).trans (image_image I.endpoint
        (fun x ↦ (S.coupon q).param (x,side.coordinate)) _)
  · simpa only [J,movePieces,moveRectangle,moved,SmoothPatch.support,image_image,comp_def] using
      (disj (S.band_subset i) (S.band_subset j) (S.disjoint_bands ne))
  · simpa only [J,movePieces,moveRectangle,moved,SmoothPatch.support,image_image,comp_def] using
      (disj (S.annulus_subset i) (S.annulus_subset j) (S.disjoint_annuli ne))
  · simpa only [J,movePieces,moveRectangle,moved,SmoothPatch.support,image_image,comp_def] using
      (disj (S.coupon_subset i) (S.coupon_subset j) (S.disjoint_coupons ne))
  · simpa only [J,movePieces,moveRectangle,moved,SmoothPatch.support,image_image,comp_def] using
      (disj (S.band_subset b) (S.annulus_subset a) (S.band_annulus b a))
  · simpa only [J,movePieces,moveRectangle,moved,SmoothPatch.support,image_image,comp_def] using
      (disj (S.coupon_subset q) (S.annulus_subset a) (S.coupon_annulus q a))
  · intro b q p
    change Fin S.bands at b
    change Fin S.coupons at q
    change p ∈ (moved _ I (bs b)).support ∩ (moved _ I (qs q)).support ↔
      ∃ e side i, S.ends (b,e) = .coupon q side i ∧
        p ∈ (moved _ I (bs b)).base e
    simp only [moved_support,moved_base]
    rw [← I.leftInvOn_endpoint.injOn.image_inter (bs b) (qs q)]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨e,side,i,he,hbase⟩ := (S.band_coupon b q x).mp hx
      exact ⟨e,side,i,he,mem_image_of_mem _ hbase⟩
    · rintro ⟨e,side,i,he,x,hbase,rfl⟩
      exact mem_image_of_mem _ ((S.band_coupon b q x).mpr ⟨e,side,i,he,hbase⟩)
  · obtain ⟨v,hv,bands,annuli,coupons,_⟩ := S.orientation
    let w (p : Space) := fderiv ℝ I.endpoint (I.symm.endpoint p) (v (I.symm.endpoint p))
    have back : MapsTo I.symm.endpoint J.support S.support := by
      rw [movePieces_support]
      rintro _ ⟨x,hx,rfl⟩
      rwa [I.leftInvOn_endpoint (slabG hx)]
    have cv := (contDiff_endpoint I.symm).continuous
    have cd := ((contDiff_endpoint I).continuous_fderiv (by simp)).comp cv
    have positive (B : SmoothPatch) (hs : B.support ⊆ slab) (pos : B.positivelyOriented v) :
        (moved B I hs).positivelyOriented w := by
      intro u hu
      have hm := hs (mem_image_of_mem B.param hu)
      change 0 < orientedVolume _ _ (w (I.endpoint (B.param u)))
      simp only [w,I.leftInvOn_endpoint hm,moved,moved_volume]
      exact mul_pos (jacobian_endpoint_pos I hm) (pos u hu)
    refine ⟨w,cd.continuousOn.clm_apply (hv.comp cv.continuousOn back),
      fun i ↦ positive _ (bs i) (bands i),
      fun i ↦ positive _ (fun _ h ↦ slabG (S.annulus_subset i h)) (annuli i),
      fun i ↦ positive _ (qs i) (coupons i),fun p hp bound ↦ ?_⟩
    obtain ⟨_,_,_,⟨i,_⟩|⟨i,_⟩⟩ := H.surface.exists_free_base (target ▸ hp) bound <;> exact i.elim0

private def imageGraph (M : ColoredMatching I G H) : ColoredRibbonSurface C [] [] where
  surface := imageSurface M
  bandColor := G.bandColor
  annulusColor := G.annulusColor
  input_colors i := i.elim0
  output_colors i := i.elim0
  couponColor := G.couponColor

private def endpointMatching (M : ColoredMatching I G H) :
    ColoredMatching AmbientIsotopy.refl (imageGraph M) H where
  bands := M.bands
  annuli := M.annuli
  coupons := M.coupons
  band_surface b := by
    rw [AmbientIsotopy.tangentEndpoint_refl,image_id]
    exact (moved_orientedSupport (G.surface.band b).toSmoothPatch I
      (fun _ h ↦ G.surface.in_slab _ (G.surface.band_subset b h))).symm.trans (M.band_surface b)
  band_bases b := by
    obtain ⟨e,he,hb⟩ := M.band_bases b
    exact ⟨e,he,fun d ↦ (image_id _).trans ((moved_base (G.surface.band b).toSmoothPatch I
      (fun _ h ↦ G.surface.in_slab _ (G.surface.band_subset b h)) d).trans (hb d))⟩
  band_color := M.band_color
  annulus_surface a := by
    rw [AmbientIsotopy.tangentEndpoint_refl,image_id]
    exact (moved_orientedSupport (G.surface.annulus a).toSmoothPatch I
      (fun _ h ↦ G.surface.in_slab _ (G.surface.annulus_subset a h))).symm.trans (M.annulus_surface a)
  annulus_direction a :=
    (image_id _).trans ((moved_base (G.surface.annulus a).toSmoothPatch I
      (fun _ h ↦ G.surface.in_slab _ (G.surface.annulus_subset a h)) _).trans (M.annulus_direction a))
  annulus_color := M.annulus_color
  coupon_surface q := by
    rw [AmbientIsotopy.tangentEndpoint_refl,image_id]
    exact (moved_orientedSupport (G.surface.coupon q).toSmoothPatch I
      (fun _ h ↦ G.surface.in_slab _ (G.surface.coupon_subset q h))).symm.trans (M.coupon_surface q)
  coupon_bases q e :=
    (image_id _).trans ((moved_base (G.surface.coupon q).toSmoothPatch I
      (fun _ h ↦ G.surface.in_slab _ (G.surface.coupon_subset q h)) e).trans (M.coupon_bases q e))
  coupon_attachments q e := by
    refine Eq.trans ?_ (M.coupon_attachments q e)
    apply List.ext_getElem
    · simp [RibbonSurface.attachmentImages,imageGraph,imageSurface,movePieces]
    · intro n hn hm
      simp only [List.getElem_map,RibbonSurface.attachmentImages,List.getElem_ofFn]
      exact (image_id _).trans (image_image I.endpoint (fun x ↦ (G.surface.coupon q).param (x,e.coordinate)) _).symm
  coupon_boundary q e := by cases e <;> exact M.coupon_boundary _ _
  coupon_color := M.coupon_color

/-- For a prescribed Euclidean endpoint agreeing with the slab matching, realize
the transported charts and factor out the remaining change of parametrizations. -/
theorem _root_.Turaev94.RibbonGraphs.ColoredMatching.exists_image_of_eqOn
    (M : ColoredMatching I G H) (J : SpaceIsotopy)
    (hJ : EqOn (fun p ↦ J.forward (1,p)) I.endpoint G.surface.support) :
    ∃ R : ColoredRibbonSurface C [] [],
      Nonempty (ColoredReplacement (fun p q ↦ q = J.forward (1,p)) G R) ∧
      Nonempty (ColoredMatching AmbientIsotopy.refl R H) := by
  refine ⟨imageGraph M,⟨?_⟩,⟨endpointMatching M⟩⟩
  exact {
    bands := Equiv.refl _
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    band_patch := fun b u hu ↦ (hJ (G.surface.band_subset b (mem_image_of_mem _ hu))).symm
    band_direction := fun _ ↦ rfl
    band_color := fun _ ↦ rfl
    annulus_patch := fun a u hu ↦ (hJ (G.surface.annulus_subset a (mem_image_of_mem _ hu))).symm
    annulus_direction := fun _ ↦ rfl
    annulus_color := fun _ ↦ rfl
    coupon_patch := fun q u hu ↦ (hJ (G.surface.coupon_subset q (mem_image_of_mem _ hu))).symm
    coupon_boundary := fun _ e ↦ by cases e <;> rfl
    coupon_color := fun _ ↦ HEq.rfl }

/-- A closed ribbon surface lies between the boundary planes. -/
theorem _root_.Turaev94.RibbonGraphs.RibbonSurface.height_mem_Ioo_of_closed
    (S : RibbonSurface 0 0) {p : Space} (hp : p ∈ S.support) : p.2.2 ∈ Ioo (0 : ℝ) 1 := by
  have hz := S.in_slab p hp
  have off (h : p.2.2 = 0 ∨ p.2.2 = 1) : False := by
    obtain ⟨_,_,_,⟨i,_⟩|⟨i,_⟩⟩ := S.exists_free_base hp h <;> exact i.elim0
  exact ⟨lt_of_le_of_ne hz.1 (fun h ↦ off (.inl h.symm)),lt_of_le_of_ne hz.2 (fun h ↦ off (.inr h))⟩

/-- Factor a closed slab matching into a simultaneous Euclidean ambient transport
of the original charts and an identity matching to the chosen endpoint charts. -/
theorem _root_.Turaev94.RibbonGraphs.ColoredMatching.exists_coloredReplacement
    (M : ColoredMatching I G H) :
    ∃ (J : SpaceIsotopy) (R : ColoredRibbonSurface C [] []),
      EqOn (fun p ↦ J.forward (1,p)) I.endpoint G.surface.support ∧
      Nonempty (ColoredReplacement (fun p q ↦ q = J.forward (1,p)) G R) ∧
      Nonempty (ColoredMatching AmbientIsotopy.refl R H) := by
  obtain ⟨J,hJ⟩ := I.exists_spaceIsotopy_eqOn G.surface.isCompact
    (fun _ hp ↦ G.surface.height_mem_Ioo_of_closed hp)
  obtain ⟨R,transport,matching⟩ := M.exists_image_of_eqOn J hJ
  exact ⟨J,R,hJ,transport,matching⟩

end
end Turaev94.KirbyCalculus
