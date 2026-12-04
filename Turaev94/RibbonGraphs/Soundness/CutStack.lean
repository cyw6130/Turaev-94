/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.ThroughStrip
public import Turaev94.RibbonGraphs.RealizationProofs.DrawnStack

/-!
# Recovering a through surface as a stack of its two halves

At a product cut of height one half, the spatial compression of each
normalized restriction is its original inclusion. The differential transports
the positive transverse half-spaces and the same lateral side follows the
directed band through the seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightStrip

open Set CategoryTheory Filter
open scoped Topology

noncomputable section

/-- The lower or upper half of the unit slab. -/
def half : Base → HeightStrip
  | .bottom => ⟨0,1/2,le_rfl,by norm_num,by norm_num⟩
  | .top => ⟨1/2,1,by norm_num,by norm_num,le_rfl⟩

private theorem half_width (e : Base) : (half e).upper - (half e).lower = 1/2 := by
  cases e <;> norm_num [half]

private theorem half_embed (e : Base) (p : Space) :
    compressHeight (half e).lower p = (half e).embed p := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (half e).lower + p.2.2/2 = (half e).lower + ((half e).upper-(half e).lower)*p.2.2
  rw [half_width]; ring

/-- Compressing a normalized half restricts the parent chart to that half of its parameter. -/
theorem compress_half_band (e : Base) (B : Band) (p : ℝ × ℝ) :
    compressHeight (half e).lower (((half e).band B).param p) =
      B.param (p.1,(half e).height p.2) :=
  (half_embed e _).trans ((half e).embed_normalize _)

private theorem embed_vector (e : Base) (q : Space × Space) :
    compressTangent (half e).lower q = ((half e).embed q.1,scaleLinear (1/2) q.2) := by
  refine Prod.ext (half_embed e _) (Prod.ext rfl (Prod.ext rfl ?_))
  change q.2.2.2/2 = (1/2 : ℝ)*q.2.2.2
  ring

private theorem scale_back (w : Space) : scaleLinear (1/2) (scaleLinear 2 w) = w := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (1/2 : ℝ)*(2*w.2.2) = _
  ring

private theorem scale_forth (w : Space) : scaleLinear 2 (scaleLinear (1/2) w) = w := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change 2*((1/2 : ℝ)*w.2.2) = _
  ring

private theorem mem_compressed_half (B : Band) (e : Base) (x : Space × Space) :
    x ∈ compressTangent (half e).lower '' ((half e).band B).orientedSupport ↔
      ∃ p ∈ unitSquare, p.2 ∈ Icc (half e).lower (half e).upper ∧ B.param p = x.1 ∧
        0 < orientedVolume (fderiv ℝ B.param p (1,0)) (fderiv ℝ B.param p (0,1)) x.2 := by
  let S := half e
  have scale : (S.upper-S.lower)⁻¹ = 2 := by rw [half_width]; norm_num
  constructor
  · rintro ⟨⟨_,w⟩,⟨p,hp,rfl,positive⟩,rfl⟩
    have hv := S.orientedVolume_band B p (scaleLinear (1/2) w)
    rw [scale,scale_forth] at hv
    refine ⟨(p.1,S.height p.2),⟨hp.1,S.height_mem_unit hp.2⟩,S.height_mem_iff.mpr hp.2,?_,?_⟩
    · exact ((half_embed e _).trans (S.embed_normalize _)).symm
    · rw [embed_vector]
      exact hv ▸ positive
  · rintro ⟨⟨u,z⟩,hp,hz,eq,pos⟩
    let p := (u,S.unitHeight z)
    have ht : S.height p.2 = z := S.height_unitHeight z
    have pt : (S.band B).param p = S.normalize x.1 := by
      change S.normalize (B.param (u,S.height p.2)) = _
      rw [ht,eq]
    refine ⟨((S.band B).param p,scaleLinear 2 x.2),⟨p,⟨hp.1,S.unitHeight_mem_iff.mpr hz⟩,rfl,?_⟩,?_⟩
    · have hv := S.orientedVolume_band B p x.2
      rw [scale,ht] at hv
      exact hv.symm ▸ pos
    · rw [embed_vector,pt,S.embed_normalize,scale_back]

/-- Splitting and recompressing a band preserves all of its oriented tangent half-spaces. -/
theorem orientedSupport_halves (B : Band) :
    B.orientedSupport = compressTangent 0 '' ((half .bottom).band B).orientedSupport ∪
      compressTangent (1/2) '' ((half .top).band B).orientedSupport := by
  ext x
  change _ ↔ x ∈ compressTangent (half .bottom).lower '' _ ∨ x ∈ compressTangent (half .top).lower '' _
  rw [mem_compressed_half,mem_compressed_half]
  constructor
  · rintro ⟨p,hp,hx,hv⟩
    obtain h|h := le_total p.2 (1/2)
    · exact .inl ⟨p,hp,⟨hp.2.1,h⟩,hx,hv⟩
    · exact .inr ⟨p,hp,⟨h,hp.2.2⟩,hx,hv⟩
  · rintro (⟨p,hp,_,hx,hv⟩|⟨p,hp,_,hx,hv⟩) <;> exact ⟨p,hp,hx,hv⟩

private theorem mem_half_side (B : Band) (e : Base) (x : Space) :
    x ∈ compressHeight (half e).lower '' ((half e).band B).directedSide ↔
      ∃ z ∈ Icc (half e).lower (half e).upper,
        B.param (if B.start = .bottom then 1 else 0,z) = x := by
  let S := half e
  let u : ℝ := if B.start = .bottom then 1 else 0
  have eq (z : ℝ) : compressHeight S.lower ((S.band B).param (u,z)) = B.param (u,S.height z) :=
    compress_half_band e B (u,z)
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨S.height z,S.height_mem_iff.mpr hz,(eq z).symm⟩
  · rintro ⟨z,hz,hx⟩
    refine ⟨_,⟨S.unitHeight z,S.unitHeight_mem_iff.mpr hz,rfl⟩,?_⟩
    exact (eq _).trans (by rw [S.height_unitHeight]; exact hx)

/-- Splitting and recompressing preserves the lateral side following the core direction. -/
theorem directedSide_halves (B : Band) :
    B.directedSide = compressHeight 0 '' ((half .bottom).band B).directedSide ∪
      compressHeight (1/2) '' ((half .top).band B).directedSide := by
  ext x
  change _ ↔ x ∈ compressHeight (half .bottom).lower '' _ ∨ x ∈ compressHeight (half .top).lower '' _
  rw [mem_half_side,mem_half_side]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain h|h := le_total z (1/2)
    · exact .inl ⟨z,⟨hz.1,h⟩,rfl⟩
    · exact .inr ⟨z,⟨h,hz.2⟩,rfl⟩
  · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
    · exact ⟨z,⟨hz.1,hz.2.trans (by change (1/2:ℝ) ≤ 1; norm_num)⟩,rfl⟩
    · exact ⟨z,⟨(show (0:ℝ) ≤ 1/2 by norm_num).trans hz.1,hz.2⟩,rfl⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- A cut with standard vertical bands and their signed colors in left-to-right order. -/
structure ColoredCut (z : ℝ) (colors : List (SignedColor C)) where
  slot : Fin G.surface.bands ≃ Fin colors.length
  collar : HasBandCollar G.surface z slot
  color : ∀ i, throughColor (G.surface.band i) (G.bandColor i) = colors.get (slot i)

variable (height_eq : ∀ i p, p ∈ unitSquare → ((G.surface.band i).param p).2.2 = p.2)

/-- Restrict the original colored bands between two specified product cuts. -/
def betweenCuts (S : HeightStrip) {a b : List (SignedColor C)}
    (lo : ColoredCut G S.lower a) (hi : ColoredCut G S.upper b) : ColoredRibbonTangle C a b :=
  let perm (e : Base) : Fin G.surface.bands ≃ Fin (e.casesOn a.length b.length) :=
    match e with | .bottom => lo.slot | .top => hi.slot
  S.coloredTangle G.surface height_eq G.bandColor perm (fun e ↦ by
    cases e
    · simpa [height,Base.coordinate] using lo.collar
    · simpa [height,Base.coordinate] using hi.collar) lo.color hi.color

/-- Re-express an interior product cut in the affine coordinates of a restricted strip. -/
def ColoredCut.restrict (S : HeightStrip) {a b w : List (SignedColor C)}
    (lo : ColoredCut G S.lower a) (hi : ColoredCut G S.upper b)
    (z : ℝ) (f : ColoredCut G (S.height z) w) :
    ColoredCut (betweenCuts G height_eq S lo hi).val z w where
  slot := f.slot
  collar := by
    have cont : Continuous S.height := continuous_const.add (continuous_const.mul continuous_id)
    have tend := cont.continuousWithinAt.tendsto_nhdsWithin (x := z) (s := Icc (0:ℝ) 1)
      (t := Icc (0:ℝ) 1) (fun _ hp ↦ S.height_mem_unit hp)
    filter_upwards [tend.eventually f.collar] with v prod
    intro i u hu
    change S.normalize ((G.surface.band i).param (u,S.height v)) = _
    rw [prod i u hu,rectangleParam_apply,rectangleParam_apply]
    exact Prod.ext rfl (Prod.ext rfl (S.unitHeight_height v))
  color := f.color

theorem betweenCuts_height (S : HeightStrip) {a b : List (SignedColor C)}
    (lo : ColoredCut G S.lower a) (hi : ColoredCut G S.upper b) (i) (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    (((betweenCuts G height_eq S lo hi).val.surface.band i).param p).2.2 = p.2 := by
  change S.unitHeight ((G.surface.band i).param (p.1,S.height p.2)).2.2 = p.2
  rw [height_eq i (p.1,S.height p.2) ⟨hp.1,S.height_mem_unit hp.2⟩,S.unitHeight_height]


variable {a : List (SignedColor C)} (lo : ColoredCut G 0 s)
  (mid : ColoredCut G (1/2) a) (hi : ColoredCut G 1 t)

/-- Both half-strips index their bands by the parent band through the same seam slot. -/
def throughCuts :
    ThroughBands (Fin G.surface.bands)
      (betweenCuts G height_eq (half .bottom) lo mid).val.surface
      (betweenCuts G height_eq (half .top) mid hi).val.surface where
  lower := Equiv.refl _
  upper := Equiv.refl _
  paired i := ⟨mid.slot i,congrArg Sum.inl (mid.slot.symm_apply_apply i).symm,
    congrArg Sum.inr (mid.slot.symm_apply_apply i).symm⟩
  seam _ := rfl
  free _ := ⟨.bottom,by rintro ⟨_,eq⟩; cases eq⟩

/-- A surface consisting of height-parametrized through bands is exactly the decorated
stack of its two rescaled halves when their common face is a full product cut. -/
def stackedHalves (annuli : G.surface.annuli = 0) (coupons : G.surface.coupons = 0) :
    StackedRepresentative (betweenCuts G height_eq (half .bottom) lo mid).val
      (betweenCuts G height_eq (half .top) mid hi).val G := by
  let L := (betweenCuts G height_eq (half .bottom) lo mid).val
  let H := (betweenCuts G height_eq (half .top) mid hi).val
  let T := throughCuts G height_eq lo mid hi
  let b := T.openComponentEquiv
  let : IsEmpty (Fin G.surface.annuli) := ⟨fun i ↦ (i.cast annuli).elim0⟩
  let : IsEmpty (Fin G.surface.coupons) := ⟨fun i ↦ (i.cast coupons).elim0⟩
  let : IsEmpty (Fin L.surface.annuli) := Fin.isEmpty
  let : IsEmpty (Fin H.surface.annuli) := Fin.isEmpty
  let : IsEmpty (Fin L.surface.coupons) := Fin.isEmpty
  let : IsEmpty (Fin H.surface.coupons) := Fin.isEmpty
  let : IsEmpty {A : JoinedBand L.surface H.surface // A.IsClosed L.surface H.surface} :=
    ⟨fun A ↦ T.not_isClosed _ A.property⟩
  have ori (i : Fin G.surface.bands) : (G.surface.band i).orientedSupport =
      compressTangent 0 '' (L.surface.band i).orientedSupport ∪
        compressTangent (1/2) '' (H.surface.band i).orientedSupport :=
    orientedSupport_halves _
  have sup (i : Fin G.surface.bands) : (G.surface.band i).support =
      compressHeight 0 '' (L.surface.band i).support ∪ compressHeight (1/2) '' (H.surface.band i).support := by
    rw [G.surface.band_support_eq_image,ori,image_union]
    exact congrArg₂ (· ∪ ·) (L.surface.fst_image_compressTangent_band 0 i)
      (H.surface.fst_image_compressTangent_band (1/2) i)
  change StackedRepresentative L H G
  refine { bands := b.symm
           annuli := Equiv.equivOfIsEmpty _ _
           coupons := Equiv.equivOfIsEmpty _ _
           support := ?_
           band_orientation := ?_
           band_direction := ?_
           band_color := ?_
           joined_annulus_orientation := isEmptyElim
           joined_annulus_direction := isEmptyElim
           joined_annulus_color := isEmptyElim
           lower_annulus := fun i ↦ isEmptyElim i
           upper_annulus := fun i ↦ isEmptyElim i
           lower_coupon := fun i ↦ isEmptyElim i
           upper_coupon := fun i ↦ isEmptyElim i }
  · rw [stackedSupport]
    simp only [RibbonPieces.support,iUnion_of_empty,union_empty,image_iUnion]
    simp only [sup,iUnion_union_distrib]
    rfl
  · intro A
    obtain ⟨i,rfl⟩ := b.surjective A
    rw [b.symm_apply_apply]
    exact (ori i).trans (T.iUnion_component i (fun j ↦
      compressTangent (stackBandData L H j).1 '' (stackBandData L H j).2.1.orientedSupport)).symm
  · intro A
    obtain ⟨i,rfl⟩ := b.surjective A
    rw [b.symm_apply_apply]
    exact (directedSide_halves (G.surface.band i)).trans (T.iUnion_component i (fun j ↦
      compressHeight (stackBandData L H j).1 '' (stackBandData L H j).2.1.directedSide)).symm
  · intro A
    obtain ⟨i,rfl⟩ := b.surjective A
    rw [b.symm_apply_apply]
    intro j hj
    have he := (congrArg T.componentEquiv hj).trans (T.componentEquiv.apply_symm_apply i)
    cases j with
    | inl j => exact congrArg G.bandColor (show j = i from he)
    | inr j => exact congrArg G.bandColor (show j = i from he)

end

end Turaev94.RibbonGraphs.HeightStrip
