/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardTransport
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Moving a colored ribbon presentation in the slab

An ambient isotopy whose endpoint fixes boundary collars transports the entire
presentation, including transversality across seams, the transverse orientation,
the ordered attachments and their colors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set Function Filter
open scoped ContDiff Topology

noncomputable section

/-- The endpoint agrees with the identity on some positive-width pair of boundary collars. -/
def AmbientIsotopy.FixesCollars (I : AmbientIsotopy) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ slab, x.2.2 ≤ δ ∨ 1-δ ≤ x.2.2 → I.endpoint x = x

private theorem AmbientIsotopy.FixesCollars.fderiv_boundary {I : AmbientIsotopy} (hI : I.FixesCollars)
    {p : Space} (hp : p ∈ slab) (boundary : p.2.2 = 0 ∨ p.2.2 = 1) :
    fderiv ℝ I.endpoint p = ContinuousLinearMap.id ℝ Space := by
  obtain ⟨δ,pos,fix⟩ := hI
  have nb : ∀ᶠ x in 𝓝 p, x.2.2 < δ ∨ 1-δ < x.2.2 :=
    ((isOpen_lt continuous_snd.snd continuous_const).union
      (isOpen_lt continuous_const continuous_snd.snd)).mem_nhds (boundary.elim
        (fun h ↦ Or.inl (show p.2.2 < δ by rw [h]; exact pos)) (fun h ↦ Or.inr (show 1-δ < p.2.2 by rw [h]; exact sub_lt_self _ pos)))
  have eq : I.endpoint =ᶠ[𝓝[slab] p] id := by
    filter_upwards [self_mem_nhdsWithin,nb.filter_mono nhdsWithin_le_nhds] with x hx near
    exact fix x hx (near.imp le_of_lt le_of_lt)
  have d := eq.fderivWithin_eq_of_mem (𝕜 := ℝ) hp
  rwa [fderivWithin_eq_fderiv (uniqueDiffOn_slab p hp) (I.differentiable_endpoint p),
    fderivWithin_eq_fderiv (uniqueDiffOn_slab p hp) differentiableAt_id,fderiv_id] at d

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l) (I : AmbientIsotopy)

theorem band_support_subset_slab (b : Fin G.bands) : (G.band b).support ⊆ slab :=
  fun p hp ↦ G.in_slab p (Or.inl (Or.inl (mem_iUnion.mpr ⟨b,hp⟩)))

theorem annulus_support_subset_slab (a : Fin G.annuli) : (G.annulus a).support ⊆ slab :=
  fun p hp ↦ G.in_slab p (Or.inl (Or.inr (mem_iUnion.mpr ⟨a,hp⟩)))

theorem coupon_support_subset_slab (q : Fin G.coupons) : (G.coupon q).support ⊆ slab :=
  fun p hp ↦ G.in_slab p (Or.inr (mem_iUnion.mpr ⟨q,hp⟩))

theorem moved_rectangle_injOn (R : Rectangle) (hs : R.support ⊆ slab) :
    InjOn (I.endpoint ∘ R.param) unitSquare := fun _ hx _ hy eq ↦ R.embedding hx hy
      (I.leftInvOn_endpoint.injOn (hs (mem_image_of_mem _ hx)) (hs (mem_image_of_mem _ hy)) eq)

/-- Apply the ambient endpoint to every parametrized piece. -/
def movedPieces : RibbonPieces where
  bands := G.bands
  annuli := G.annuli
  coupons := G.coupons
  band b := ⟨⟨(G.band b).toSmoothPatch.moved I (G.band_support_subset_slab b),
    moved_rectangle_injOn I _ (G.band_support_subset_slab b)⟩,(G.band b).start⟩
  coupon q := ⟨⟨(G.coupon q).toSmoothPatch.moved I (G.coupon_support_subset_slab q),
    moved_rectangle_injOn I _ (G.coupon_support_subset_slab q)⟩⟩
  annulus a :=
    { toSmoothPatch := (G.annulus a).toSmoothPatch.moved I (G.annulus_support_subset_slab a)
      periodic t ht u := congrArg I.endpoint ((G.annulus a).periodic t ht u)
      embedding := fun _ hx _ hy eq ↦ (G.annulus a).embedding hx hy (I.leftInvOn_endpoint.injOn
        (G.annulus_support_subset_slab a (mem_image_of_mem _ ⟨⟨hx.1.1,hx.1.2.le⟩,hx.2⟩))
        (G.annulus_support_subset_slab a (mem_image_of_mem _ ⟨⟨hy.1.1,hy.1.2.le⟩,hy.2⟩)) eq)
      increasing := (G.annulus a).increasing }

theorem movedPieces_support : (G.movedPieces I).support = I.endpoint '' G.support := by
  simp only [RibbonPieces.support,image_union,image_iUnion]
  have b (i : Fin G.bands) := (G.band i).toSmoothPatch.moved_support I (G.band_support_subset_slab i)
  have a (i : Fin G.annuli) := (G.annulus i).toSmoothPatch.moved_support I (G.annulus_support_subset_slab i)
  have q (i : Fin G.coupons) := (G.coupon i).toSmoothPatch.moved_support I (G.coupon_support_subset_slab i)
  exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (congrArg iUnion (funext b))
    (congrArg iUnion (funext a))) (congrArg iUnion (funext q))

private theorem image_disjoint {A B : Set Space} (ha : A ⊆ slab) (hb : B ⊆ slab)
    (hd : Disjoint A B) : Disjoint (I.endpoint '' A) (I.endpoint '' B) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  exact hd.le_bot ⟨hx,I.leftInvOn_endpoint.injOn (hb hy) (ha hx) eq ▸ hy⟩

private theorem image_standard {n : ℕ} (j : Fin n) (z : ℝ) (hz : z = 0 ∨ z = 1) :
    I.endpoint '' standardInterval j z = standardInterval j z :=
  (show EqOn I.endpoint id (standardInterval j z) from fun _ h ↦ I.fixed 1
    ⟨zero_le_one,le_rfl⟩ _ (h.2.2 ▸ hz)).image_eq.trans (image_id _)

private theorem image_mem_of_slab {A : Set Space} (hs : A ⊆ slab) {x : Space} (hx : x ∈ slab) :
    I.endpoint x ∈ I.endpoint '' A ↔ x ∈ A :=
  ⟨fun ⟨_,hy,eq⟩ ↦ I.leftInvOn_endpoint.injOn (hs hy) hx eq ▸ hy, mem_image_of_mem _⟩

theorem moved_band_coupon (b : Fin G.bands) (q : Fin G.coupons) (p : Space) :
    p ∈ ((G.movedPieces I).band b).support ∩ ((G.movedPieces I).coupon q).support ↔
    ∃ e side i, G.ends (b,e) = .coupon q side i ∧ p ∈ ((G.movedPieces I).band b).base e := by
  change p ∈ ((G.band b).toSmoothPatch.moved I (G.band_support_subset_slab b)).support ∩
    ((G.coupon q).toSmoothPatch.moved I (G.coupon_support_subset_slab q)).support ↔
    ∃ e side i, G.ends (b,e) = .coupon q side i ∧ p ∈ ((G.band b).toSmoothPatch.moved I (G.band_support_subset_slab b)).base e
  simp only [SmoothPatch.moved_support,SmoothPatch.moved_base]
  rw [← I.leftInvOn_endpoint.injOn.image_inter (G.band_support_subset_slab b) (G.coupon_support_subset_slab q)]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨e,side,i,inc,he⟩ := (G.band_coupon b q x).mp hx
    exact ⟨e,side,i,inc,mem_image_of_mem _ he⟩
  · rintro ⟨e,side,i,inc,x,hx,rfl⟩
    exact mem_image_of_mem _ ((G.band_coupon b q x).mpr ⟨e,side,i,inc,hx⟩)

theorem moved_smooth_seams {p : Space} (hp : p ∈ (G.movedPieces I).support) :
    ∃ (U : Set Space) (g : Space → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ (G.movedPieces I).support, g x = 0 := by
  rw [G.movedPieces_support] at hp ⊢
  obtain ⟨y,hy,rfl⟩ := hp
  have hs := G.in_slab y hy
  obtain ⟨U,g,ho,hU,sm,dg,zeros⟩ := G.smooth_seams y hy
  have inv := I.leftInvOn_endpoint hs
  refine ⟨I.symm.endpoint ⁻¹' U,g ∘ I.symm.endpoint,ho.preimage I.symm.contDiff_endpoint.continuous,
    (show I.symm.endpoint (I.endpoint y) ∈ U by rwa [inv]),sm.comp I.symm.contDiff_endpoint,?_,?_⟩
  · rw [fderiv_comp _ (sm.differentiable (by decide) _) (I.symm.differentiable_endpoint _),inv]
    intro zero
    apply dg
    apply ContinuousLinearMap.ext
    intro v
    have eq := DFunLike.congr_fun zero (fderiv ℝ I.endpoint y v)
    change (fderiv ℝ g y) (fderiv ℝ I.symm.endpoint (I.endpoint y) (fderiv ℝ I.endpoint y v)) = 0 at eq
    rwa [I.leftInverse_fderiv_endpoint hs v] at eq
  · rintro _ ⟨h, x,hx,rfl⟩
    change g (I.symm.endpoint (I.endpoint x)) = 0
    change I.symm.endpoint (I.endpoint x) ∈ U at h
    rw [I.leftInvOn_endpoint (G.in_slab _ hx)] at h ⊢
    exact zeros x ⟨h,hx⟩

theorem moved_orientation (hI : I.FixesCollars) :
    ∃ v : Space → Space, ContinuousOn v (G.movedPieces I).support ∧
      (∀ b, ((G.movedPieces I).band b).positivelyOriented v) ∧
      (∀ a, ((G.movedPieces I).annulus a).positivelyOriented v) ∧
      (∀ q, ((G.movedPieces I).coupon q).positivelyOriented v) ∧
      ∀ p ∈ (G.movedPieces I).support, p.2.2 = 0 ∨ p.2.2 = 1 →
        0 < orientedVolume (1,0,0) (0,0,1) (v p) := by
  obtain ⟨v,cont,bands,annuli,coupons,free⟩ := G.orientation
  let v' (p : Space) := fderiv ℝ I.endpoint (I.symm.endpoint p) (v (I.symm.endpoint p))
  have back : MapsTo I.symm.endpoint (I.endpoint '' G.support) G.support := by
    rintro _ ⟨x,hx,rfl⟩
    exact (congrArg (· ∈ G.support) (I.leftInvOn_endpoint (G.in_slab _ hx))).mpr hx
  have cv := I.symm.contDiff_endpoint.continuous
  have cD := (I.contDiff_endpoint.continuous_fderiv (by decide)).comp cv
  have pos (P : SmoothPatch) (hs : P.support ⊆ slab) (hp : P.positivelyOriented v) :
      (P.moved I hs).positivelyOriented v' := by
    intro p h
    have hsl := hs (mem_image_of_mem P.param h)
    change 0 < orientedVolume (fderiv ℝ (I.endpoint ∘ P.param) p _) (fderiv ℝ (I.endpoint ∘ P.param) p _)
      (fderiv ℝ I.endpoint (I.symm.endpoint (I.endpoint (P.param p))) (v (I.symm.endpoint (I.endpoint (P.param p)))))
    rw [I.leftInvOn_endpoint hsl,P.moved_volume]
    exact mul_pos (I.jacobian_endpoint_pos hsl) (hp p h)
  rw [G.movedPieces_support]
  refine ⟨v',cD.continuousOn.clm_apply (cont.comp cv.continuousOn back),
    fun b ↦ pos _ (G.band_support_subset_slab b) (bands b),
    fun a ↦ pos _ (G.annulus_support_subset_slab a) (annuli a),
    fun q ↦ pos _ (G.coupon_support_subset_slab q) (coupons q),fun p hp hb ↦ ?_⟩
  have h := I.symm.fixed 1 ⟨zero_le_one,le_rfl⟩ p hb
  change I.symm.endpoint p = p at h
  have mem : p ∈ G.support := (congrArg (· ∈ G.support) h).mp (back hp)
  change 0 < orientedVolume _ _ (fderiv ℝ I.endpoint (I.symm.endpoint p) (v (I.symm.endpoint p)))
  rw [h,hI.fderiv_boundary (G.in_slab p mem) hb]
  exact free p mem hb

theorem moved_collars (hI : I.FixesCollars) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      (∀ p : Space, p.2.2 ∈ Icc 0 δ → (p ∈ (G.movedPieces I).support ↔
        ∃ i : Fin k, p ∈ standardInterval i p.2.2)) ∧
      ∀ p : Space, p.2.2 ∈ Icc (1-δ) 1 → (p ∈ (G.movedPieces I).support ↔
        ∃ i : Fin l, p ∈ standardInterval i p.2.2) := by
  obtain ⟨a,ha,fix⟩ := hI
  obtain ⟨b,hb,half,lo,hi⟩ := G.collars
  let δ := min a b
  have hδ : δ < 1/2 := (min_le_right a b).trans_lt half
  have eq (p : Space) (hs : p ∈ slab) (h : p.2.2 ≤ a ∨ 1-a ≤ p.2.2) :
      p ∈ (G.movedPieces I).support ↔ p ∈ G.support := by
    rw [G.movedPieces_support]
    nth_rw 1 [← fix p hs h]
    exact image_mem_of_slab I (fun x hx ↦ G.in_slab x hx) hs
  refine ⟨δ,lt_min ha hb,hδ,fun p ⟨hp,hq⟩ ↦ ?_,fun p ⟨hp,hq⟩ ↦ ?_⟩
  · exact (eq p ⟨hp,by linarith⟩ (Or.inl (hq.trans (min_le_left a b)))).trans
      (lo p ⟨hp,hq.trans (min_le_right a b)⟩)
  · exact (eq p ⟨by linarith,hq⟩ (Or.inr (by linarith [min_le_left a b]))).trans
      (hi p ⟨by linarith [min_le_right a b],hq⟩)

theorem disjoint_moved_support {P Q : SmoothPatch} (hp : P.support ⊆ slab)
    (hq : Q.support ⊆ slab) (h : Disjoint P.support Q.support) :
    Disjoint (P.moved I hp).support (Q.moved I hq).support := by
  rw [P.moved_support,Q.moved_support]
  exact image_disjoint I hp hq h

/-- A ribbon presentation with the same indexing, marking and parametrized cores after
a collar-preserving ambient motion. -/
def moved (hI : I.FixesCollars) : RibbonSurface k l where
  toRibbonPieces := G.movedPieces I
  arity := G.arity
  ends := G.ends
  interval := G.interval
  ordered := G.ordered
  base_eq b e := by
    change Fin G.bands at b
    change ((G.band b).toSmoothPatch.moved I (G.band_support_subset_slab b)).base e = _
    rw [SmoothPatch.moved_base]
    split
    next i eq =>
      change G.ends (b,e) = Port.input i at eq
      have h := G.base_eq b e
      rw [eq] at h
      exact (congrArg (I.endpoint '' ·) h).trans (image_standard I i 0 (Or.inl rfl))
    next i eq =>
      change G.ends (b,e) = Port.output i at eq
      have h := G.base_eq b e
      rw [eq] at h
      exact (congrArg (I.endpoint '' ·) h).trans (image_standard I i 1 (Or.inr rfl))
    next q side i eq =>
      change Fin G.coupons at q
      change G.ends (b,e) = Port.coupon q side i at eq
      have h := G.base_eq b e
      rw [eq] at h
      exact (congrArg (I.endpoint '' ·) h).trans (image_image I.endpoint
        (fun x ↦ (G.coupon q).param (x,side.coordinate)) _)
  disjoint_bands := fun i j ne ↦ disjoint_moved_support I (G.band_support_subset_slab i) (G.band_support_subset_slab j)
    (G.disjoint_bands ne)
  disjoint_annuli := fun i j ne ↦ disjoint_moved_support I (G.annulus_support_subset_slab i) (G.annulus_support_subset_slab j)
    (G.disjoint_annuli ne)
  disjoint_coupons := fun i j ne ↦ disjoint_moved_support I (G.coupon_support_subset_slab i) (G.coupon_support_subset_slab j)
    (G.disjoint_coupons ne)
  band_annulus := fun b a ↦ disjoint_moved_support I (G.band_support_subset_slab b) (G.annulus_support_subset_slab a)
    (G.band_annulus b a)
  coupon_annulus := fun q a ↦ disjoint_moved_support I (G.coupon_support_subset_slab q) (G.annulus_support_subset_slab a)
    (G.coupon_annulus q a)
  band_coupon := G.moved_band_coupon I
  in_slab := by
    rw [G.movedPieces_support]
    rintro _ ⟨p,hp,rfl⟩
    exact I.endpoint_mapsTo (G.in_slab p hp)
  smooth_seams := fun _ ↦ G.moved_smooth_seams I
  orientation := G.moved_orientation I hI
  collars := G.moved_collars I hI

end RibbonSurface

end

end Turaev94.RibbonGraphs
