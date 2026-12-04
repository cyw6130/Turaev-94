/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.WidthContraction
public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.CategoryProofs.ChainReparam

/-!
# The colored ribbon surface obtained by narrowing its strands

The fixed ends retain the coupon attachments and the external product collars.
Narrowing restricts each sheet with positive parameter determinant, so the
original local defining functions and transverse orientation field still apply.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.WidthContraction

open Set CategoryTheory
open scoped ContDiff

noncomputable section

variable (W : WidthContraction) (τ : ℝ)

private theorem bandMap_det (p : ℝ × ℝ) : 0 < stripDet (fderiv ℝ (W.bandMap τ) p) := by
  let k (v : ℝ) := W.factor τ (LateralPlacement.profile W.endMargin v)
  have sk : ContDiff ℝ ∞ k := by unfold k factor LateralPlacement.profile; fun_prop
  let dk := fderiv ℝ k p.2
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L := ((k p.2) • x + (p.1-1/2) • (dk.comp y)).prod y
  have hd : HasFDerivAt (W.bandMap τ) L p :=
    ((((sk.differentiable (by decide) p.2).hasFDerivAt.comp p hasFDerivAt_snd).mul
      (hasFDerivAt_fst.sub_const (1/2))).const_add (1/2)).prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  simpa [stripDet,L,x,y] using (show 0 < k p.2 from (W.factor_mem τ (W.profile_mem p.2)).1)

private theorem annulusMap_det (p : ℝ × ℝ) : 0 < stripDet (fderiv ℝ (W.annulusMap τ) p) := by
  let k := W.factor τ 1
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (k • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd : HasFDerivAt (W.annulusMap τ) L p :=
    hasFDerivAt_fst.prodMk (((hasFDerivAt_snd.sub_const (1/2)).const_mul k).const_add (1/2))
  simpa [hd.fderiv,stripDet,L] using (show 0 < k from (W.factor_mem τ (right_mem_Icc.mpr zero_le_one)).1)

private theorem volume_pos_comp {P : SmoothPatch} {f : ℝ × ℝ → ℝ × ℝ}
    (sf : ContDiff ℝ ∞ f) {p : ℝ × ℝ} (hd : 0 < stripDet (fderiv ℝ f p)) {w : Space}
    (pos : 0 < orientedVolume (fderiv ℝ P.param (f p) (1,0)) (fderiv ℝ P.param (f p) (0,1)) w) :
    0 < orientedVolume (fderiv ℝ (P.param ∘ f) p (1,0)) (fderiv ℝ (P.param ∘ f) p (0,1)) w := by
  rw [fderiv_comp p (P.smooth.differentiable (by decide) _) (sf.differentiable (by decide) _)]
  exact (orientedVolume_comp_strip _ _ w).symm ▸ mul_pos hd pos

/-- Narrow the bands and annuli with a common time parameter and retain the coupons. -/
def pieces (G : RibbonPieces) : RibbonPieces :=
  { G with band := fun i ↦ W.band (G.band i) τ, annulus := fun a ↦ W.annulus (G.annulus a) τ }

theorem band_subset (B : Band) : (W.band B τ).support ⊆ B.support := by
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨_,W.bandMap_mem τ hq,rfl⟩

theorem annulus_subset (A : Annulus) : (W.annulus A τ).support ⊆ A.support := by
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨_,W.annulusMap_mem τ hq,rfl⟩

theorem support_subset (G : RibbonPieces) : (W.pieces τ G).support ⊆ G.support :=
  union_subset_union (union_subset_union (iUnion_mono fun _ ↦ band_subset W τ _)
    (iUnion_mono fun _ ↦ annulus_subset W τ _)) Subset.rfl

theorem band_base (B : Band) (e : Base) : (W.band B τ).base e = B.base e := by
  apply image_congr
  intro x _
  apply congrArg B.param
  apply W.bandMap_end
  cases e with
  | bottom => exact .inl (half_pos W.endMargin_pos).le
  | top => exact .inr (sub_le_self _ (half_pos W.endMargin_pos).le)

private theorem interior_band_height {k l} (G : RibbonSurface k l) (b : Fin G.bands)
    (q : ℝ × ℝ) (hq : q ∈ unitSquare) (hv : q.2 ∈ Ioo 0 1) :
    ((G.band b).param q).2.2 ∈ Ioo (0:ℝ) 1 := by
  let p := (G.band b).param q
  have mem : p ∈ (G.band b).support := ⟨q,hq,rfl⟩
  have hs : p ∈ G.support := .inl (.inl (mem_iUnion.mpr ⟨b,mem⟩))
  have ne (hz : p.2.2 = 0 ∨ p.2.2 = 1) : False := by
    obtain ⟨j,e,base,_⟩ := G.exists_free_base hs hz
    obtain rfl : b = j := by
      by_contra h
      exact disjoint_left.mp (G.disjoint_bands h) mem ((G.band j).base_subset_support _ base)
    obtain ⟨x,hx,eq⟩ := base
    have he : e.coordinate ∈ Icc (0:ℝ) 1 := by cases e <;> norm_num [Base.coordinate]
    have same := congrArg Prod.snd ((G.band b).embedding ⟨hx,he⟩ hq eq)
    cases e <;> dsimp [Base.coordinate] at same <;> rcases hv with ⟨h₁,h₂⟩ <;> linarith
  exact ⟨(G.in_slab p hs).1.lt_of_ne (fun h ↦ ne (.inl h.symm)),
    (G.in_slab p hs).2.lt_of_ne (fun h ↦ ne (.inr h))⟩

private def removedRegion {k l} (G : RibbonSurface k l) : Set Space :=
  (⋃ b, (G.band b).param '' (unitSquare ∩ {q | q.2 ∈ Icc (W.endMargin/2) (1-W.endMargin/2)})) ∪
    ⋃ a, (G.annulus a).support

private theorem compact_removedRegion {k l} (G : RibbonSurface k l) :
    IsCompact (W.removedRegion G) :=
  (isCompact_iUnion fun b ↦ (((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_Icc.preimage continuous_snd)).image (G.band b).smooth.continuous)).union
    (isCompact_iUnion fun a ↦ (G.annulus a).isCompact_support)

private theorem removedRegion_interior {k l} (G : RibbonSurface k l) {p : Space}
    (hp : p ∈ W.removedRegion G) : p.2.2 ∈ Ioo (0:ℝ) 1 := by
  rcases hp with hb | ha
  · obtain ⟨b,q,⟨hq,hv⟩,rfl⟩ := mem_iUnion.mp hb
    exact interior_band_height G b q hq ⟨(half_pos W.endMargin_pos).trans_le hv.1,
      hv.2.trans_lt (sub_lt_self _ (half_pos W.endMargin_pos))⟩
  · obtain ⟨a,ha⟩ := mem_iUnion.mp ha
    exact G.annulus_interior a ha

private theorem mem_pieces_of_notMem_removedRegion {k l} (G : RibbonSurface k l) {p : Space}
    (hp : p ∈ G.support) (out : p ∉ W.removedRegion G) : p ∈ (W.pieces τ G.toRibbonPieces).support := by
  rcases hp with (hb | ha) | hc
  · obtain ⟨b,q,hq,rfl⟩ := mem_iUnion.mp hb
    have endpt : q.2 ≤ W.endMargin/2 ∨ 1-W.endMargin/2 ≤ q.2 := by
      by_contra! h
      exact out (.inl (mem_iUnion.mpr ⟨b,q,⟨hq,h.1.le,h.2.le⟩,rfl⟩))
    exact .inl (.inl (mem_iUnion.mpr ⟨b,q,hq,congrArg (G.band b).param (W.bandMap_end τ q endpt)⟩))
  · exact False.elim (out (.inr ha))
  · exact .inr hc

private theorem collars {k l} (G : RibbonSurface k l) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      (∀ p : Space, p.2.2 ∈ Icc 0 δ → (p ∈ (W.pieces τ G.toRibbonPieces).support ↔
        ∃ i : Fin k, p ∈ standardInterval i p.2.2)) ∧
      ∀ p : Space, p.2.2 ∈ Icc (1-δ) 1 → (p ∈ (W.pieces τ G.toRibbonPieces).support ↔
        ∃ i : Fin l, p ∈ standardInterval i p.2.2) := by
  obtain ⟨a,ha,half,bot,top⟩ := G.collars
  let dist (p : Space) := min p.2.2 (1-p.2.2)
  have cont : Continuous dist :=
    (continuous_snd.comp continuous_snd).min (continuous_const.sub (continuous_snd.comp continuous_snd))
  obtain ⟨r,hr,bound⟩ := (W.compact_removedRegion G).exists_forall_le' cont.continuousOn
    (fun p hp ↦ lt_min (W.removedRegion_interior G hp).1 (sub_pos.mpr (W.removedRegion_interior G hp).2))
  let δ := min a (r/2)
  have small : δ < r := (min_le_right ..).trans_lt (half_lt_self hr)
  have eq (p : Space) (h : dist p ≤ δ) :
      p ∈ (W.pieces τ G.toRibbonPieces).support ↔ p ∈ G.support :=
    ⟨fun hp ↦ W.support_subset τ _ hp,fun hp ↦ W.mem_pieces_of_notMem_removedRegion τ G hp
      (fun hm ↦ small.not_ge ((bound p hm).trans h))⟩
  refine ⟨δ,lt_min ha (half_pos hr),(min_le_left ..).trans_lt half,fun p hp ↦
    (eq p ((min_le_left ..).trans hp.2)).trans (bot p ⟨hp.1,hp.2.trans (min_le_left ..)⟩),fun p hp ↦ ?_⟩
  have small' : δ ≤ a := min_le_left ..
  exact (eq p ((min_le_right ..).trans (by linarith only [hp.1]))).trans
    (top p ⟨by linarith only [small',hp.1],hp.2⟩)

/-- The narrowed surface has the same external boundary, ports and attachment intervals. -/
def surface {k l} (G : RibbonSurface k l) : RibbonSurface k l where
  toRibbonPieces := W.pieces τ G.toRibbonPieces
  arity := G.arity
  ends := G.ends
  interval := G.interval
  ordered := G.ordered
  base_eq i e := (W.band_base τ _ _).trans (G.base_eq i e)
  disjoint_bands i j h := (G.disjoint_bands h).mono (band_subset W τ _) (band_subset W τ _)
  disjoint_annuli i j h := (G.disjoint_annuli h).mono (annulus_subset W τ _) (annulus_subset W τ _)
  disjoint_coupons := G.disjoint_coupons
  band_annulus i j := (G.band_annulus i j).mono (band_subset W τ _) (annulus_subset W τ _)
  coupon_annulus i j := (G.coupon_annulus i j).mono_right (annulus_subset W τ _)
  band_coupon i q p := by
    change p ∈ (W.band (G.band i) τ).support ∩ (G.coupon q).support ↔ _
    constructor
    · rintro ⟨hb,hq⟩
      obtain ⟨e,a,j,h,he⟩ := (G.band_coupon i q p).mp ⟨band_subset W τ _ hb,hq⟩
      exact ⟨e,a,j,h,(W.band_base τ (G.band i) e).symm ▸ he⟩
    · rintro ⟨e,a,j,h,he⟩
      exact ⟨(W.band _ τ).base_subset_support e he,
        ((G.band_coupon i q p).mpr ⟨e,a,j,h,(W.band_base τ (G.band i) e) ▸ he⟩).2⟩
  in_slab p hp := G.in_slab p (W.support_subset τ _ hp)
  smooth_seams p hp := by
    obtain ⟨U,g,hU,mem,smooth,reg,eq⟩ := G.smooth_seams p (W.support_subset τ _ hp)
    exact ⟨U,g,hU,mem,smooth,reg,fun x hx ↦ eq x ⟨hx.1,W.support_subset τ _ hx.2⟩⟩
  orientation := by
    obtain ⟨v,cont,hb,ha,hq,endpt⟩ := G.orientation
    refine ⟨v,cont.mono (W.support_subset τ _),?_,?_,hq,fun p hp ↦ endpt p (W.support_subset τ _ hp)⟩
    · intro b p hp
      exact volume_pos_comp (P := (G.band b).toSmoothPatch)
        (W.smooth_bandMap.comp (contDiff_const.prodMk contDiff_id)) (bandMap_det W τ p)
        (hb b _ (W.bandMap_mem τ hp))
    · intro a p hp
      exact volume_pos_comp (P := (G.annulus a).toSmoothPatch)
        (W.smooth_annulusMap.comp (contDiff_const.prodMk contDiff_id)) (annulusMap_det W τ p)
        (ha a _ (W.annulusMap_mem τ hp))
  collars := by exact collars W τ G

/-- The narrowed colored graph with its original band, annulus and coupon labels. -/
def graph {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t) : ColoredRibbonSurface C s t :=
  { G with surface := W.surface τ G.surface }

private theorem blackboard_iff (P : SmoothPatch) :
    P.IsBlackboard ↔ P.positivelyOriented (fun _ ↦ (0,-1,0)) := by
  have eq (x y : Space) : orientedVolume x y (0,-1,0) = pictureArea (picture x) (picture y) := by
    dsimp [orientedVolume,pictureArea,picture]
    ring
  simp only [SmoothPatch.IsBlackboard,SmoothPatch.positivelyOriented,eq]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

theorem coreCurve (r : G.surface.Strand) :
    (W.graph τ G).surface.coreCurve r = G.surface.coreCurve r := by
  funext v
  cases r with
  | inl b => exact congrArg (G.surface.band b).param (W.bandMap_core τ v)
  | inr a => exact congrArg (G.surface.annulus a).param (W.annulusMap_core τ v)

/-- Narrowing retains the index and real coordinate of each core parameter. -/
def points : G.surface.CorePoint ≃ (W.graph τ G).surface.CorePoint where
  toFun p := ⟨p.1,p.2.val,by obtain ⟨b|a,t⟩ := p <;> exact t.property⟩
  invFun p := ⟨p.1,p.2.val,by obtain ⟨b|a,t⟩ := p <;> exact t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem interior (p : G.surface.CorePoint) :
    (W.graph τ G).surface.InteriorParameter (W.points τ G p) ↔ G.surface.InteriorParameter p := by
  obtain ⟨b|a,v⟩ := p <;> rfl

theorem location (p : G.surface.CorePoint) :
    (W.graph τ G).surface.location (W.points τ G p) = G.surface.location p :=
  congrArg picture (congrFun (W.coreCurve τ G p.1) p.2.val)

theorem tangent (p : G.surface.CorePoint) :
    (W.graph τ G).surface.tangent (W.points τ G p) = G.surface.tangent p :=
  congrArg (fun f : ℝ → Space ↦ deriv (picture ∘ f) p.2.val) (W.coreCurve τ G p.1)

theorem heightFunction (r : G.surface.Strand) :
    (W.graph τ G).surface.heightFunction r = G.surface.heightFunction r :=
  funext fun z ↦ congrArg (fun x : Space ↦ x.2.2) (congrFun (W.coreCurve τ G r) z)

theorem depthCoord (p : G.surface.CorePoint) :
    (W.graph τ G).surface.depthCoord (W.points τ G p) = G.surface.depthCoord p :=
  congrArg (fun x : Space ↦ x.2.1) (congrFun (W.coreCurve τ G p.1) p.2.val)

theorem overcrossing (p q : G.surface.CorePoint) :
    (W.graph τ G).surface.Overcrossing (W.points τ G p) (W.points τ G q) ↔ G.surface.Overcrossing p q := by
  simp only [RibbonSurface.Overcrossing,W.location,W.depthCoord]

/-- The narrowed surface has the same projected cores and coupon frames. -/
def projection (D : StandardProjection G) : StandardProjection (W.graph τ G) where
  frame := D.frame
  flat := D.flat
  disjoint_frames := D.disjoint_frames
  band_blackboard b := by
    apply (blackboard_iff _).mpr
    intro p hp
    exact volume_pos_comp (P := (G.surface.band b).toSmoothPatch)
      (W.smooth_bandMap.comp (contDiff_const.prodMk contDiff_id)) (bandMap_det W τ p)
      ((blackboard_iff _).mp (D.band_blackboard b) _ (W.bandMap_mem τ hp))
  annulus_blackboard a := by
    apply (blackboard_iff _).mpr
    intro p hp
    exact volume_pos_comp (P := (G.surface.annulus a).toSmoothPatch)
      (W.smooth_annulusMap.comp (contDiff_const.prodMk contDiff_id)) (annulusMap_det W τ p)
      ((blackboard_iff _).mp (D.annulus_blackboard a) _ (W.annulusMap_mem τ hp))
  coupon_blackboard := D.coupon_blackboard
  regular p := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    rw [W.tangent]
    exact D.regular p
  separated_depth p q h eq := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    obtain ⟨q,rfl⟩ := (W.points τ G).surjective q
    rw [W.location, W.location] at eq
    rw [W.depthCoord,W.depthCoord]
    exact D.separated_depth p q (fun he ↦ h (congrArg _ he)) eq
  double_points p q r h eq := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    obtain ⟨q,rfl⟩ := (W.points τ G).surjective q
    obtain ⟨r,rfl⟩ := (W.points τ G).surjective r
    rw [W.location,W.location] at eq
    exact (D.double_points p q r ((W.overcrossing τ G p q).mp h) eq).imp (congrArg _) (congrArg _)
  transverse p q h := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    obtain ⟨q,rfl⟩ := (W.points τ G).surjective q
    rw [W.tangent,W.tangent]
    exact D.transverse p q ((W.overcrossing τ G p q).mp h)
  interior_crossings p q h := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    obtain ⟨q,rfl⟩ := (W.points τ G).surjective q
    rw [W.interior,W.interior]
    exact D.interior_crossings p q ((W.overcrossing τ G p q).mp h)
  coupon_contacts p q := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    rw [W.location]
    obtain ⟨b|a,t⟩ := p <;> exact D.coupon_contacts _ q

end

end Turaev94.RibbonGraphs.WidthContraction
