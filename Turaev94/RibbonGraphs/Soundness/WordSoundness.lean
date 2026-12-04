/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.YangBaxter
public import Turaev94.RibbonGraphs.Soundness.SnakeModel
public import Turaev94.RibbonGraphs.Soundness.CurlModelAlgebra
public import Turaev94.RibbonGraphs.Soundness.GeneralCouponBelt
public import Turaev94.RibbonGraphs.Soundness.GeneralCouponInputBelt
public import Turaev94.RibbonGraphs.Soundness.ClosedCoupon
import Turaev94.RibbonGraphs.Soundness.InverseModels
import Turaev94.RibbonGraphs.Soundness.MixedTwistSlide
import Turaev94.RibbonGraphs.Soundness.MonoidalLaws

/-!
# Geometric evaluation of word relations

The categorical and monoidal closure preserves equality of geometric evaluations.
For the fundamental relations the remaining geometric tests are reconstruction on
two-event snakes, inverse mixed crossings and positive curls. On a coupon, the
tests are transport along two ordered blocks and assembly of the rotated belt.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory RibbonGraphs SignedColor

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Evaluate using the geometric category supplied by the existence witness. -/
noncomputable abbrev HasRibbonGraphCategory.evalInGeom (M : HasRibbonGraphCategory C)
    {s t : List (SignedColor C)} (w : RibbonWord s t) := M.some.evalInGeom w

namespace RibbonWord

/-- A surface represents the evaluated word exactly when it can be assembled from its generators. -/
theorem geometricModel_iff_evalInGeom_eq (M : RibbonGraphCategoryData C) {s t : List (SignedColor C)}
    {w : RibbonWord s t} {G : ColoredRibbonSurface C s t} :
    GeometricModel w G ↔ M.evalInGeom w = cast (M.same s t).symm G.isotopyClass := by
  refine ⟨fun e ↦ e.evalInGeom_eq M,fun e ↦ ?_⟩
  obtain ⟨H,h⟩ := exists_geometricModel ⟨M⟩ w
  apply h.isotopy
  apply (H.isotopyClass_eq_iff G).mp
  simpa only [cast_cast,cast_eq] using congrArg (cast (M.same s t)) ((h.evalInGeom_eq M).symm.trans e)

/-- The evaluated reading of a specified complete slice represents its decorated surface. -/
def _root_.Turaev94.RibbonGraphCategoryData.Reconstructs (M : RibbonGraphCategoryData C)
    {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {P : StandardProjection G}
    (d : P.SlicedProjection) : Prop := M.evalInGeom d.readWord = cast (M.same s t).symm d.realization

/-- Three explicit families of sliced surfaces testing I.(3.2). -/
structure MoveReconstructions (M : RibbonGraphCategoryData C) : Prop where
  snake (a : SignedColor C) : ∃ R : ℝ, Nonempty (Curl.Levels R) ∧
    ∃ d : (Snake.projection R a).SlicedProjection, M.Reconstructs d
  mixed (i : CrossingSign) (V W : C) : M.Reconstructs
    (Crossing.slicing (Crossing.signedDepth i) (Crossing.signedDepth_ne_zero i) (up W) (down V))
  curl (V : C) : ∃ (D : Curl.Drawing .pos) (d : (D.projection V).SlicedProjection), M.Reconstructs d

private theorem reconstructs_mixed_iff (M : RibbonGraphCategoryData C) (i : CrossingSign) (V W : C) :
    M.Reconstructs (Crossing.slicing (Crossing.signedDepth i) (Crossing.signedDepth_ne_zero i) (up W) (down V)) ↔
      M.evalInGeom (y i.reverse W V) = Crossing.arrow M i (up W) (down V) := by
  unfold RibbonGraphCategoryData.Reconstructs
  rw [Crossing.evalInGeom_slicing_mixed]
  rfl

/-- Reconstruction on these three specific types of surfaces is necessary and sufficient
for the geometric soundness of all eleven local tangle relations. -/
theorem fundamental_sound_iff (M : RibbonGraphCategoryData C) :
    (∀ {s t} {f g : RibbonWord s t}, FundamentalRelation f g → M.evalInGeom f = M.evalInGeom g) ↔
      MoveReconstructions M := by
  constructor
  · intro h
    obtain ⟨D⟩ := Curl.nonempty_drawing .pos
    constructor
    · intro a
      obtain ⟨d,_⟩ := Snake.exists_slicing_readWord D.levels a
      refine ⟨D.radius,⟨D.levels⟩,d,(Snake.evalInGeom_word_eq_id_iff D.levels M a d).mp ?_⟩
      cases a with
      | down V => exact h (.snakeDown V)
      | up V => exact h (.snakeUp V)
    · intro i V W
      exact (reconstructs_mixed_iff M i V W).mpr
        ((Crossing.mixed_cancel_iff M i V W).1.mp (h (.mixedLeft i V W)))
    · intro V
      obtain ⟨d,_⟩ := D.exists_slicing_readWord V
      exact ⟨D,d,(evalInGeom_twistSquared_iff_curl M D V d).mp (h (.twistSquared V))⟩
  · intro h s t f g r
    have snake (a : SignedColor C) : M.evalInGeom (Snake.word a) = M.evalInGeom (.id [a]) := by
      obtain ⟨R,⟨L⟩,d,hd⟩ := h.snake a
      exact (Snake.evalInGeom_word_eq_id_iff L M a d).mpr hd
    have cross := @evalInGeom_crossing_cancel C _ _ _ (RibbonGraphCat C) M.category M.monoidal
      (fun a ↦ a) M.same M.append M.vertical (fun G H ↦ (M.stack G H).2)
    have twistPair := @evalInGeom_twist_cancel C _ _ _ (RibbonGraphCat C) M.category M.monoidal
      (fun a ↦ a) M.same M.append M.vertical (fun G H ↦ (M.stack G H).2)
    cases r with
    | yangBaxter U V W => exact evalInGeom_yangBaxter M U V W
    | snakeDown V => exact snake (down V)
    | snakeUp V => exact snake (up V)
    | crossPosNeg V W => exact cross .pos V W
    | crossNegPos V W => exact cross .neg V W
    | twistPosNeg V => exact twistPair .pos V
    | twistNegPos V => exact twistPair .neg V
    | slideTwist i V W => exact CrossingTwist.evalInGeom_x_twist M i V W
    | mixedLeft i V W =>
      exact (Crossing.mixed_cancel_iff M i V W).1.mpr
        ((reconstructs_mixed_iff M i V W).mp (h.mixed i V W))
    | mixedRight i V W =>
      exact (Crossing.mixed_cancel_iff M i V W).2.mpr
        ((reconstructs_mixed_iff M i V W).mp (h.mixed i V W))
    | twistSquared V =>
      obtain ⟨D,d,hd⟩ := h.curl V
      exact (evalInGeom_twistSquared_iff_curl M D V d).mpr hd

/-- The two geometric identifications for arbitrary ordered coupon attachments. -/
structure CouponModels (M : RibbonGraphCategoryData C) : Prop where
  slide {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t) (i : CrossingSign) (V : C) :
    letI := M.category
    let c := ofGenerator (.coupon f)
    M.evalInGeom (c.tensor (.id [down V])) =
      (CouponSlide.blockIso M i V s).inv ≫ M.evalInGeom ((id [down V]).tensor c) ≫ (CouponSlide.blockIso M i V t).hom
  belt {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t) :
    GeometricModel ((fullTwist .neg s).comp ((ofGenerator (.coupon f)).comp (fullTwist .pos t)))
      (CouponBelt.surface f (-1))

/-- A geometric identification for each boundary twist supplies the entire belt
family, independently of the coupon and its label. -/
theorem CouponModels.of_block_moves (M : RibbonGraphCategoryData C)
    (turn : ∀ (i : CrossingSign) (s : List (SignedColor C)),
      M.evalInGeom (fullTwist i s) = CouponBelt.bundleArrow M (match i with | .neg => -1 | .pos => 1) s)
    (pass : ∀ {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t) (i : CrossingSign) (V : C),
      letI := M.category
      let c := ofGenerator (.coupon f)
      M.evalInGeom (c.tensor (.id [down V])) =
        (CouponSlide.blockIso M i V s).inv ≫ M.evalInGeom ((id [down V]).tensor c) ≫ (CouponSlide.blockIso M i V t).hom) :
    CouponModels M where
  slide := pass
  belt f := (geometricModel_iff_evalInGeom_eq M).mpr
    ((CouponBelt.evalInGeom_belt_of_bundle M (turn .neg _) (turn .pos _) f).trans
      (CouponBelt.evalInGeom_coupon_eq_surface M f))

private theorem coupon_sound_iff (M : RibbonGraphCategoryData C) :
    (∀ {s t} {f g : RibbonWord s t}, CouponRelation f g → M.evalInGeom f = M.evalInGeom g) ↔
      CouponModels M := by
  constructor
  · intro h
    constructor
    · intro s t f i V
      exact (CouponSlide.evalInGeom_slide_iff M f i V).mp (h (.slide f i V))
    · intro s t f
      exact (geometricModel_iff_evalInGeom_eq M).mpr ((h (.belt f)).trans (CouponBelt.evalInGeom_coupon_eq_surface M f))
  · intro h s t f g r
    cases r with
    | slide f i V => exact (CouponSlide.evalInGeom_slide_iff M f i V).mpr (h.slide f i V)
    | belt f => exact ((h.belt f).evalInGeom_eq M).trans (CouponBelt.evalInGeom_coupon_eq_surface M f).symm

/-- Equality of evaluations is closed under every structural rule of the word presentation. -/
theorem evalInGeom_eq_of_local_relations (M : RibbonGraphCategoryData C) {coupons : Bool}
    (tangle : ∀ {s t} {f g : RibbonWord s t}, FundamentalRelation f g → M.evalInGeom f = M.evalInGeom g)
    (coupon : coupons = true → ∀ {s t} {f g : RibbonWord s t}, CouponRelation f g → M.evalInGeom f = M.evalInGeom g)
    {s t : List (SignedColor C)} {f g : RibbonWord s t} (h : WordEquiv coupons f g) :
    M.evalInGeom f = M.evalInGeom g := by
  let := M.category
  let := M.monoidal
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | comp _ _ ih jh => exact congrArg₂ (@CategoryStruct.comp (RibbonGraphCat C) M.category.toCategoryStruct _ _ _) ih jh
  | tensor _ _ ih jh =>
    exact congrArg₂ (fun x y ↦ @Quiver.Hom.cast (RibbonGraphCat C) M.category.toQuiver
      _ _ _ _ (M.append _ _) (M.append _ _) (x ⊗ₘ y)) ih jh
  | idComp => exact @Category.id_comp (RibbonGraphCat C) M.category _ _ _
  | compId => exact @Category.comp_id (RibbonGraphCat C) M.category _ _ _
  | assoc => exact @Category.assoc (RibbonGraphCat C) M.category _ _ _ _ _ _ _
  | tensorId s t => exact @evalInGeom_tensor_id C _ _ _ (RibbonGraphCat C) M.category M.monoidal (fun a ↦ a) M.same M.append s t
  | interchange f g j k =>
    exact @evalInGeom_interchange C _ _ _ (RibbonGraphCat C) M.category M.monoidal
      (fun a ↦ a) M.same M.append _ _ _ _ _ _ f g j k
  | tensorAssoc f g j =>
    exact @evalInGeom_tensor_assoc (RibbonGraphCat C) M.category M.monoidal C _ _ _
      (fun a ↦ a) M.same M.append _ _ _ _ _ _ M.assoc f g j
  | tensorUnitLeft f =>
    exact @evalInGeom_tensor_unit_left (RibbonGraphCat C) M.category M.monoidal C _ _ _
      (fun a ↦ a) M.same M.append _ _ M.unit (fun x ↦ (M.unitors x).1) f
  | tensorUnitRight f =>
    exact @evalInGeom_tensor_unit_right (RibbonGraphCat C) M.category M.monoidal C _ _ _
      (fun a ↦ a) M.same M.append _ _ M.unit (fun x ↦ (M.unitors x).2) f
  | tangle r => exact tangle r
  | coupon b r => exact coupon b r

/-- A reconstruction theorem for complete slices supplies the three actual move diagrams. -/
theorem MoveReconstructions.of_reconstruction (M : RibbonGraphCategoryData C)
    (h : ∀ {s t} {G : ColoredRibbonSurface C s t} {P : StandardProjection G} (d : P.SlicedProjection),
      cast (M.same s t).symm d.realization = M.evalInGeom d.readWord) : MoveReconstructions M := by
  obtain ⟨D⟩ := Curl.nonempty_drawing .pos
  constructor
  · intro a
    obtain ⟨d,_⟩ := Snake.exists_slicing_readWord D.levels a
    exact ⟨_,⟨D.levels⟩,d,(h d).symm⟩
  · intro i V W
    exact (h _).symm
  · intro V
    obtain ⟨d,_⟩ := D.exists_slicing_readWord V
    exact ⟨D,d,(h d).symm⟩

/-- Soundness of the tangle presentation follows from reconstruction on the three
families alone, for words on arbitrary ordered boundaries. -/
theorem evalInGeom_eq_of_tangle_equiv_of_moveReconstructions (M : RibbonGraphCategoryData C)
    (moves : MoveReconstructions M) {s t : List (SignedColor C)} {f g : RibbonWord s t}
    (h : WordEquiv false f g) : M.evalInGeom f = M.evalInGeom g :=
  evalInGeom_eq_of_local_relations M (coupons := false) ((fundamental_sound_iff M).mpr moves) (fun b ↦ nomatch b) h

/-- All word equivalences preserve the geometric value precisely when the three
sliced move families and the two coupon identifications hold. -/
theorem wordEquiv_sound_iff (M : HasRibbonGraphCategory C) :
    (∀ {s t} {f g : RibbonWord s t}, WordEquiv true f g → M.evalInGeom f = M.evalInGeom g) ↔
      MoveReconstructions M.some ∧ CouponModels M.some := by
  constructor
  · intro h
    exact ⟨(fundamental_sound_iff M.some).mp (fun r ↦ h (.tangle r)),
      (coupon_sound_iff M.some).mp (fun r ↦ h (.coupon rfl r))⟩
  · rintro ⟨h,k⟩
    exact evalInGeom_eq_of_local_relations M.some ((fundamental_sound_iff M.some).mpr h)
      (fun _ ↦ (coupon_sound_iff M.some).mpr k)

end RibbonWord

end Turaev94
