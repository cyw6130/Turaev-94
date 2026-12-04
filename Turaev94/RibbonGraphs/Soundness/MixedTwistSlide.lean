/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeneralCoupon
import Turaev94.RibbonGraphs.Soundness.GeneralCouponStack
import Turaev94.RibbonGraphs.JuxtaposedSurface
import Turaev94.RibbonGraphs.Soundness.YangBaxterBlock
import Turaev94.RibbonGraphs.Soundness.TwistSlideMotion
import Turaev94.RibbonGraphs.RealizationProofs.ThroughIsotopy

/-!
# Sliding a helicoid through an arbitrarily oriented crossing

The motion for a twist and a crossing acts on the entire two-band charts.
Transport the oriented patches through the seam and follow each signed
color to the opposite slot. The moving helicoid may have either core
orientation, independently of the orientation of the stationary band.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CrossingTwist

open CategoryTheory MonoidalCategory Set SignedColor RibbonWord TwistSlide

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

private theorem twist_range (a : SignedColor C) {p : Space}
    (hp : p ∈ (Twist.coloredTangle 1 a).val.surface.support) : p.1 ∈ Icc (9/10:ℝ) (11/10) := by
  obtain ⟨⟨u,z⟩,h,rfl⟩ := (Twist.pieces_support 1 (strandStart a)) ▸ hp
  change 1 + Twist.radius (u,z)*Twist.cosine 1 z ∈ _
  have hr : |Twist.radius (u,z)| ≤ 1/10 := abs_le.mpr ⟨by dsimp [Twist.radius]; linarith [h.1.1],
    by dsimp [Twist.radius]; linarith [h.1.2]⟩
  have hm := abs_le.mp ((abs_mul _ _).trans_le
    ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Twist.angle 1 z)) (abs_nonneg _)).trans
      ((mul_one _).le.trans hr)))
  change 1 + Twist.radius (u,z) * Real.cos (Twist.angle 1 z) ∈ Icc _ _
  constructor <;> linarith [hm.1,hm.2]

variable (a b : SignedColor C)

private def lowerPlacement : LateralPlacement (verticalTangle [a]).val.surface
    (Twist.coloredTangle 1 b).val.surface :=
  TriplePoint.Exchange.placement
    (fun p hp ↦ by simpa using (TriplePoint.Exchange.vertical_bounds a p hp).2)
    (fun p hp ↦ by linarith [(twist_range b hp).1])

private def upperPlacement : LateralPlacement (Twist.coloredTangle 1 b).val.surface
    (verticalTangle [a]).val.surface :=
  TriplePoint.Exchange.placement
    (fun p hp ↦ by norm_num; linarith [(twist_range b hp).2])
    (fun p hp ↦ (TriplePoint.Exchange.vertical_bounds a p hp).1)

private abbrev lowerPair : ColoredRibbonSurface C [a,b] [a,b] :=
  (lowerPlacement a b).coloredSurface

private abbrev upperPair : ColoredRibbonSurface C [b,a] [b,a] :=
  (upperPlacement a b).coloredSurface

private theorem lower_chart (i : Fin 2) (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    ((lowerPair a b).surface.band i).param p = pairParam 1 i p := by
  let P := lowerPlacement a b
  fin_cases i
  · refine (P.leftInclusion.band (0 : Fin 1) p hp).trans ?_
    change lateralShift (fun _ ↦ 0) (rectangleParam (0 : Fin 1) p) = pairParam 1 0 p
    simp [pairParam,lateralShift,rectangleParam]
    rfl
  · refine (P.rightInclusion.band (0 : Fin 1) p hp).trans ?_
    change lateralShift (fun _ ↦ ((1 : ℕ) : ℝ)) (Twist.param 1 p) = pairParam 1 1 p
    simp [pairParam]

private theorem upper_chart (i : Fin 2) (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    ((upperPair a b).surface.band i).param p = pairParam 0 i p := by
  let P := upperPlacement a b
  fin_cases i
  · refine (P.leftInclusion.band (0 : Fin 1) p hp).trans ?_
    change lateralShift (fun _ ↦ 0) (Twist.param 1 p) = pairParam 0 0 p
    simp [pairParam]
  · refine (P.rightInclusion.band (0 : Fin 1) p hp).trans ?_
    obtain ⟨u,z⟩ := p
    change lateralShift (fun _ ↦ ((1 : ℕ) : ℝ)) (rectangleParam (0 : Fin 1) (u,z)) = pairParam 0 1 (u,z)
    simp [pairParam, rectangleParam_apply, lateralShift]
    ring

variable {d : ℝ} (hd : d ≠ 0)

private def lowerThrough : ThroughBands (Fin 2) (lowerPair a b).surface
    (crossingTangle d hd a b).val.surface where
  lower := Equiv.refl _
  upper := Equiv.refl _
  paired i := by
    fin_cases i
    · exact ⟨0,rfl,rfl⟩
    · exact ⟨1,rfl,rfl⟩
  seam i := by change Fin 2 at i; fin_cases i <;> rfl
  free i := ⟨.bottom,by
    rintro ⟨j,he⟩
    change Fin 2 at j
    fin_cases j <;> fin_cases i <;> cases he⟩

private def upperThrough : ThroughBands (Fin 2) (crossingTangle d hd a b).val.surface
    (upperPair a b).surface where
  lower := Equiv.refl _
  upper := Fin.revPerm
  paired i := by
    fin_cases i
    · exact ⟨1,rfl,rfl⟩
    · exact ⟨0,rfl,rfl⟩
  seam i := by change Fin 2 at i; fin_cases i <;> rfl
  free i := ⟨.bottom,by rintro ⟨_,he⟩; cases he⟩


private theorem joined_pair {r s t : List (SignedColor C)} {G : ColoredRibbonSurface C r s}
    {H : ColoredRibbonSurface C s t} {K : ColoredRibbonSurface C r t}
    (T : ThroughBands (Fin 2) G.surface H.surface) (S : StackedRepresentative G H K) (i : Fin 2) :
    (K.surface.band (S.bands (T.openComponentEquiv i))).orientedSupport =
      compressTangent 0 '' (G.surface.band (T.lower i)).orientedSupport ∪
      compressTangent (1/2) '' (H.surface.band (T.upper i)).orientedSupport :=
  (S.band_orientation _).trans (T.iUnion_component i fun b ↦
    compressTangent (stackBandData G H b).1 '' (stackBandData G H b).2.1.orientedSupport)

private theorem bandOnly {r s t : List (SignedColor C)} {G : ColoredRibbonSurface C r s}
    {H : ColoredRibbonSurface C s t} {K : ColoredRibbonSurface C r t}
    (T : ThroughBands (Fin 2) G.surface H.surface) (S : StackedRepresentative G H K)
    (g : G.surface.annuli = 0 ∧ G.surface.coupons = 0) (h : H.surface.annuli = 0 ∧ H.surface.coupons = 0) :
    IsEmpty (Fin K.surface.annuli) ∧ IsEmpty (Fin K.surface.coupons) := by
  constructor <;> constructor
  · intro i
    obtain ⟨(i|i)|c,rfl⟩ := S.annuli.surjective i
    exacts [(i.cast g.1).elim0,(i.cast h.1).elim0,T.not_isClosed _ c.property]
  · intro i
    obtain ⟨i|i,rfl⟩ := S.coupons.surjective i
    exacts [(i.cast g.2).elim0,(i.cast h.2).elim0]

private theorem slide {K K' : ColoredRibbonSurface C [a,b] [b,a]}
    (S : StackedRepresentative (lowerPair a b) (crossingTangle d hd a b).val K)
    (S' : StackedRepresentative (crossingTangle d hd a b).val (upperPair a b) K')
    (hz : d = 1 ∨ d = -1) : AmbientIsotopic K K' := by
  obtain ⟨I,lo,hi⟩ := TwistSlide.exists_isotopy hz
  let T := lowerThrough a b hd
  let T' := upperThrough a b hd
  let u := T.openComponentEquiv.trans S.bands
  let v := T'.openComponentEquiv.trans S'.bands
  let e := u.symm.trans v
  have slabBand {r s : List (SignedColor C)} (J : ColoredRibbonSurface C r s) (i : Fin J.surface.bands) :
      (J.surface.band i).support ⊆ slab := fun p hp ↦ J.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨i,hp⟩)))
  have bands (j : Fin K.surface.bands) :
      I.tangentEndpoint '' (K.surface.band j).orientedSupport = (K'.surface.band (e j)).orientedSupport := by
    obtain ⟨i,rfl⟩ := u.surjective j
    rw [show e (u i) = v i from congrArg v (u.symm_apply_apply i)]
    dsimp only [u,v,Equiv.trans_apply]
    rw [joined_pair T S,joined_pair T' S',image_union]
    refine congrArg₂ (· ∪ ·)
      (CouponBelt.compressed_orientation (slabBand _ _) (.inl rfl) ?_)
      (CouponBelt.compressed_orientation (slabBand _ _) (.inr rfl) ?_)
    · intro p hp
      change I.endpoint (compressHeight 0 (((lowerPair a b).surface.band i).param p)) = _
      rw [lower_chart a b i p hp]
      exact lo i p hp
    · intro p hp
      change _ = compressHeight (1/2) (((upperPair a b).surface.band i.rev).param p)
      rw [upper_chart a b i.rev p hp]
      exact hi i p hp
  obtain ⟨g,g'⟩ := bandOnly T S ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  obtain ⟨h,h'⟩ := bandOnly T' S' ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  refine ⟨I,⟨{
    bands := e, annuli := Equiv.equivOfIsEmpty _ _, coupons := Equiv.equivOfIsEmpty _ _
    band_surface := bands, band_bases := ?_, band_color := ?_
    annulus_surface := isEmptyElim, annulus_direction := isEmptyElim, annulus_color := isEmptyElim
    coupon_surface := isEmptyElim, coupon_bases := isEmptyElim, coupon_attachments := isEmptyElim
    coupon_boundary := isEmptyElim, coupon_color := isEmptyElim }⟩⟩
  · intro j
    have sup : I.endpoint '' (K.surface.band j).support = (K'.surface.band (e j)).support := by
      rw [K.surface.band_support_eq_image,K'.surface.band_support_eq_image,← bands,image_image,image_image]
      rfl
    have fixed (d : Base) : EqOn I.endpoint id ((K.surface.band j).base d) := by
      intro p hp
      apply I.fixed 1 ⟨zero_le_one,le_rfl⟩
      rw [K.surface.base_eq] at hp
      cases he : K.surface.ends (j,d) with
      | input i => rw [he] at hp; exact Or.inl hp.2.2
      | output i => rw [he] at hp; exact Or.inr hp.2.2
      | coupon q _ _ => exact isEmptyElim q
    obtain ⟨B,hs,hb⟩ := band_bases_of_base_subset (G := K) (H := K') (b := j) (d := e j)
      isEmptyElim isEmptyElim isEmptyElim (fun d ↦ by
        rw [← sup,← (fixed d).image_eq_self]
        exact image_mono ((K.surface.band j).base_subset_support d))
    exact ⟨B,hs,fun d ↦ (fixed d).image_eq_self.trans (hb d)⟩
  · intro j
    obtain ⟨i,rfl⟩ := u.surjective j
    rw [show e (u i) = v i from congrArg v (u.symm_apply_apply i)]
    refine (S.band_color _ (.inl (T.lower i)) rfl).symm.trans (Eq.trans ?_
      (S'.band_color _ (.inl (T'.lower i)) rfl))
    fin_cases i <;> rfl

/-- Either branch orientation is allowed in the surface matching for sliding a twist. -/
theorem slide_geometricModels (M : RibbonGraphCategoryData C) (i : CrossingSign)
    {x : RibbonWord [a,b] [b,a]} {w : RibbonWord [b] [b]}
    (hx : GeometricModel x (crossingTangle (Crossing.signedDepth i) (Crossing.signedDepth_ne_zero i) a b).val)
    (hw : GeometricModel w (Twist.coloredTangle 1 b).val) :
    ∃ K, GeometricModel (((RibbonWord.id [a]).tensor w).comp x) K ∧
      GeometricModel (x.comp (w.tensor (.id [a]))) K := by
  obtain ⟨K,⟨S⟩⟩ := (M.stack (lowerPair a b) _).1
  obtain ⟨K',⟨S'⟩⟩ := (M.stack _ (upperPair a b)).1
  have hz : Crossing.signedDepth i = 1 ∨ Crossing.signedDepth i = -1 := by cases i <;> simp [Crossing.signedDepth]
  have h := slide a b (Crossing.signedDepth_ne_zero i) S S' hz
  exact ⟨K,.comp (.tensor (.vertical _) hw ⟨(lowerPlacement a b).juxtaposition⟩) hx ⟨S⟩,
    .isotopy (.comp hx (.tensor hw (.vertical _) ⟨(upperPlacement a b).juxtaposition⟩) ⟨S'⟩)
      (ambientIsotopic_equivalence.symm h)⟩

/-- The geometric twist slide for a downward moving band, with either orientation of
the other band whenever its crossing word has the specified geometric model. -/
theorem evalInGeom_slide (M : RibbonGraphCategoryData C) (i : CrossingSign) (V : C)
    {x : RibbonWord [a,down V] [down V,a]}
    (hx : GeometricModel x (crossingTangle (Crossing.signedDepth i) (Crossing.signedDepth_ne_zero i) a (down V)).val) :
    M.evalInGeom (((RibbonWord.id [a]).tensor (twist .pos V)).comp x) =
      M.evalInGeom (x.comp ((twist .pos V).tensor (.id [a]))) := by
  obtain ⟨_,l,r⟩ := slide_geometricModels a (down V) M i hx (.generator (.twist .pos V))
  exact (l.evalInGeom_eq M).trans (r.evalInGeom_eq M).symm

/-- I.(3.2.f) on the two native downward crossing generators. -/
theorem evalInGeom_x_twist (M : RibbonGraphCategoryData C) (i : CrossingSign) (V W : C) :
    M.evalInGeom (((RibbonWord.id [down V]).tensor (twist .pos W)).comp (xCross i V W)) =
      M.evalInGeom ((xCross i V W).comp ((twist .pos W).tensor (.id [down V]))) :=
  evalInGeom_slide (down V) M i W (by cases i <;> exact .generator _)

end

end Turaev94.RibbonGraphs.CrossingTwist
