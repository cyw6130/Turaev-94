/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeneralCouponRotation
import Turaev94.RibbonGraphs.CategoryProofs.PortMatching
import Turaev94.RibbonGraphs.Soundness.YangBaxterMotion

/-!
# The rigid belt relation on all ordered coupon boundaries

Apply one relative rotation to the entire three-level stack. The lower strip
acquires an integral turn, the upper strip the opposite turn. In the middle
strip every parameter of the original surface returns to its starting point.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponBelt

open CategoryTheory Set SignedColor RibbonWord

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

private theorem twice_orientation {P Q : SmoothPatch} (n : ℤ) (a : ℝ) (ha : a = 0 ∨ a = 1/2)
    (hslab : P.support ⊆ slab)
    (h : ∀ p ∈ unitSquare, (stackIsotopy n).endpoint (compressHeight (1/2) (compressHeight a (P.param p))) =
      compressHeight (1/2) (compressHeight a (Q.param p))) :
    (stackIsotopy n).tangentEndpoint '' (compressTangent (1/2) '' (compressTangent a '' P.orientedSupport)) =
      compressTangent (1/2) '' (compressTangent a '' Q.orientedSupport) := by
  rw [← P.compress_orientedSupport,← Q.compress_orientedSupport]
  refine compressed_orientation (a := 1/2) ?_ (.inr rfl) h
  rw [SmoothPatch.compress_support]
  rintro _ ⟨x,hx,rfl⟩
  have hz := hslab hx
  change a+x.2.2/2 ∈ Icc 0 1
  cases ha with
  | inl e => rw [e]; constructor <;> linarith [hz.1,hz.2]
  | inr e => rw [e]; constructor <;> linarith [hz.1,hz.2]

private theorem band_slab (J : ColoredRibbonSurface C s t) (i : Fin J.surface.bands) :
    (J.surface.band i).support ⊆ slab := fun p hp ↦ J.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨i,hp⟩)))

private theorem coupon_slab (J : ColoredRibbonSurface C s t) (q : Fin J.surface.coupons) :
    (J.surface.coupon q).support ⊆ slab := fun p hp ↦ J.surface.in_slab p (.inr (mem_iUnion.mpr ⟨q,hp⟩))

private theorem middle_orientation (n : ℤ) (P : SmoothPatch) (h : P.support ⊆ slab) :
    (stackIsotopy n).tangentEndpoint '' (compressTangent (1/2) '' (compressTangent 0 '' P.orientedSupport)) =
      compressTangent (1/2) '' (compressTangent 0 '' P.orientedSupport) :=
  twice_orientation n 0 (.inl rfl) h (fun p hp ↦ stackIsotopy_middle n _ (h ⟨p,hp,rfl⟩))

private theorem middle_set (n : ℤ) (A : Set Space) (h : A ⊆ slab) :
    (stackIsotopy n).endpoint '' (compressHeight (1/2) '' (compressHeight 0 '' A)) =
      compressHeight (1/2) '' (compressHeight 0 '' A) := by
  simp only [image_image]
  apply image_congr
  exact fun x hx ↦ stackIsotopy_middle n x (h hx)

namespace TurnStack

variable {n : ℤ} (S : TurnStack G 0) (T : TurnStack G n)

private theorem move_band (b : Fin G.surface.bands) :
    (stackIsotopy n).tangentEndpoint '' (S.whole.surface.band (S.bands b)).orientedSupport =
      (T.whole.surface.band (T.bands b)).orientedSupport := by
  rw [S.band_orientation,T.band_orientation]
  simp only [image_union,image_iUnion]
  refine congrArg₂ (fun A B : Set (Space × Space) ↦ A ∪ B) (congrArg₂ (· ∪ ·)
    (middle_orientation n _ (band_slab G b)) ?_) ?_
  · refine iUnion_congr (fun i ↦ iUnion_congr (fun _ ↦ ?_))
    exact twice_orientation n (1/2) (.inr rfl) (band_slab (bundle 0 t).val i) (stackIsotopy_output n t i)
  · refine iUnion_congr (fun i ↦ iUnion_congr (fun _ ↦ ?_))
    exact compressed_orientation (band_slab (bundle 0 s).val i) (.inl rfl) (stackIsotopy_input n s i)

private theorem move_coupon (q : Fin G.surface.coupons) :
    let i := S.coupons q
    let j := T.coupons q
    let I := stackIsotopy n
    I.tangentEndpoint '' (S.whole.surface.coupon i).orientedSupport = (T.whole.surface.coupon j).orientedSupport ∧
    (∀ e, I.endpoint '' (S.whole.surface.coupon i).base e = (T.whole.surface.coupon j).base e) ∧
    (∀ e, (S.whole.surface.attachmentImages i e).map (I.endpoint '' ·) = T.whole.surface.attachmentImages j e) ∧
    (∀ e, S.whole.surface.couponBoundary S.whole.bandColor i e = T.whole.surface.couponBoundary T.whole.bandColor j e) ∧
    HEq (S.whole.couponColor i) (T.whole.couponColor j) := by
  let A := S.output.lower_coupon q
  let B := S.input.upper_coupon (S.output.coupons (.inl q))
  let D := T.output.lower_coupon q
  let E := T.input.upper_coupon (T.output.coupons (.inl q))
  dsimp only
  rw [S.coupon_index,T.coupon_index]
  refine ⟨?_,?_,?_,fun e ↦ (B.boundary e).symm.trans ((A.boundary e).symm.trans ((D.boundary e).trans (E.boundary e))),
    B.color.symm.trans (A.color.symm.trans (D.color.trans E.color))⟩
  · rw [← B.orientation,← A.orientation,← E.orientation,← D.orientation]
    exact middle_orientation n _ (coupon_slab G q)
  · intro e
    rw [← B.bases,← A.bases,← E.bases,← D.bases]
    exact middle_set n _ (((G.surface.coupon q).base_subset_support e).trans (coupon_slab G q))
  · intro e
    rw [← B.attachments,← A.attachments,← E.attachments,← D.attachments]
    simp only [List.map_map]
    apply List.map_congr_left
    intro A hA
    apply middle_set
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    rintro _ ⟨x,hx,rfl⟩
    exact coupon_slab G q ((G.surface.coupon q).base_subset_support e ⟨x,
      ⟨(G.surface.interval q e i).left_pos.le.trans hx.1,hx.2.trans (G.surface.interval q e i).right_lt_one.le⟩,rfl⟩)

/-- Relative ambient belt rotation for every annulus-free middle graph, with its
actual input and output bundles and every ordered coupon decoration. -/
theorem ambientIsotopic (he : G.surface.annuli = 0) : AmbientIsotopic S.whole T.whole := by
  let I := stackIsotopy n
  let hc := stackIsotopy_collared n
  let m := I.matching_mapColoredSurface S.whole hc
  let b := S.bands.symm.trans T.bands
  let c := S.coupons.symm.trans T.coupons
  let := S.no_annuli he
  let := T.no_annuli he
  have band (j : Fin S.whole.surface.bands) :
      I.tangentEndpoint '' (S.whole.surface.band j).orientedSupport = (T.whole.surface.band (b j)).orientedSupport := by
    obtain ⟨i,rfl⟩ := S.bands.surjective j
    simpa only [b,Equiv.trans_apply,Equiv.symm_apply_apply] using move_band S T i
  have cup (j : Fin S.whole.surface.coupons) := move_coupon S T (S.coupons.symm j)
  dsimp only at cup
  simp only [Equiv.apply_symm_apply] at cup
  refine ⟨I,⟨{
    bands := b, annuli := Equiv.equivOfIsEmpty _ _, coupons := c
    band_surface := band, band_bases := ?_, band_color := ?_
    annulus_surface := isEmptyElim, annulus_direction := isEmptyElim, annulus_color := isEmptyElim
    coupon_surface := fun j ↦ (cup j).1, coupon_bases := fun j ↦ (cup j).2.1
    coupon_attachments := fun j ↦ (cup j).2.2.1, coupon_boundary := fun j ↦ (cup j).2.2.2.1
    coupon_color := fun j ↦ (show HEq (S.whole.couponColor j) (S.whole.couponColor (S.coupons (S.coupons.symm j))) from
      (S.coupons.apply_symm_apply j).symm ▸ HEq.rfl).trans (move_coupon S T (S.coupons.symm j)).2.2.2.2 }⟩⟩
  · intro j
    let H := I.mapColoredSurface S.whole hc
    have eq : (H.surface.band j).support = (T.whole.surface.band (b j)).support := by
      exact (H.surface.band_support_eq_image j).trans ((congrArg (Prod.fst '' ·)
        ((m.band_surface j).symm.trans (band j))).trans (T.whole.surface.band_support_eq_image (b j)).symm)
    obtain ⟨e,hs,hb⟩ := band_bases_eq_of_support_eq H T.whole c
      (fun q a ↦ ((m.coupon_attachments q a).symm.trans ((cup q).2.2.1 a)))
      (fun q a ↦ (m.coupon_boundary q a).symm.trans ((cup q).2.2.2.1 a)) j (b j) eq
    exact ⟨e,hs,fun a ↦ (I.mapPatch_base _ (band_slab S.whole j) a).symm.trans (hb a)⟩
  · intro j
    obtain ⟨i,rfl⟩ := S.bands.surjective j
    simpa only [b,Equiv.trans_apply,Equiv.symm_apply_apply] using (S.band_color i).trans (T.band_color i).symm

end TurnStack

/-- An integral turn of zero is the identity on every ordered block. -/
theorem ambientIsotopic_bundle_zero (s : List (SignedColor C)) :
    AmbientIsotopic (bundle 0 s).val (verticalTangle s).val := by
  apply BraidStrips.ambientIsotopic_of_band_charts (G := (bundle 0 s).val) (H := (verticalTangle s).val)
    AmbientIsotopy.refl (Equiv.refl _) rfl rfl rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  intro i ⟨u,z⟩ hp
  exact bundle_zero_chart s i u z hp.2.2

/-- The geometric bundle arrow, including every signed band of the ordered boundary. -/
def bundleArrow (M : RibbonGraphCategoryData C) (n : ℤ) (s : List (SignedColor C)) :=
  cast (M.same s s).symm (bundle n s).val.isotopyClass

private theorem turnStack_eq (M : RibbonGraphCategoryData C) {n : ℤ} (T : TurnStack G n) :
    letI := M.category
    cast (M.same _ _).symm T.whole.isotopyClass =
      bundleArrow M n s ≫ cast (M.same _ _).symm G.isotopyClass ≫ bundleArrow M (-n) t := by
  let := M.category
  exact ((M.stack _ _).2 _ ⟨T.input⟩).trans (congrArg (bundleArrow M n s ≫ ·) ((M.stack _ _).2 _ ⟨T.output⟩))

/-- The geometric belt equality for arbitrary ordered input and output lists. -/
theorem bundle_belt (M : RibbonGraphCategoryData C) (n : ℤ) (G : ColoredRibbonSurface C s t)
    (he : G.surface.annuli = 0) :
    letI := M.category
    bundleArrow M n s ≫ cast (M.same _ _).symm G.isotopyClass ≫ bundleArrow M (-n) t =
      cast (M.same _ _).symm G.isotopyClass := by
  let := M.category
  have existsStack (k : ℤ) : Nonempty (TurnStack G k) := by
    obtain ⟨H,⟨A⟩⟩ := (M.stack G (bundle (-k) t).val).1
    obtain ⟨K,⟨B⟩⟩ := (M.stack (bundle k s).val H).1
    exact ⟨⟨H,K,A,B⟩⟩
  obtain ⟨S⟩ := existsStack 0
  obtain ⟨T⟩ := existsStack n
  have eq := (turnStack_eq M T).symm.trans ((congrArg (cast (M.same s t).symm)
    (S.ambientIsotopic T he).isotopyClass_eq.symm).trans (turnStack_eq M S))
  have zero (w : List (SignedColor C)) : bundleArrow M 0 w = 𝟙 (show RibbonGraphCat C from w) :=
    (congrArg (cast (M.same w w).symm) (ambientIsotopic_bundle_zero w).isotopyClass_eq).trans (M.vertical w)
  rw [neg_zero,zero,zero] at eq
  exact eq.trans ((@Category.id_comp (RibbonGraphCat C) M.category _ _ _).trans (@Category.comp_id (RibbonGraphCat C) M.category _ _ _))

/-- Specializing the middle graph to its generator retains the morphism label and
its complete boundary lists. -/
theorem bundle_coupon_belt (M : RibbonGraphCategoryData C) (n : ℤ) (f : boundaryObject s ⟶ boundaryObject t) :
    letI := M.category
    bundleArrow M n s ≫ M.evalInGeom (.ofGenerator (.coupon f)) ≫ bundleArrow M (-n) t =
      M.evalInGeom (.ofGenerator (.coupon f)) :=
  bundle_belt M n (ElementaryCoupon.coloredSurface s t f) rfl

/-- The turns on downward singleton boundaries are the evaluated recursive words. -/
theorem evalInGeom_fullTwist_down (M : RibbonGraphCategoryData C) (i : CrossingSign) (V : C) :
    M.evalInGeom (fullTwist i [down V]) = bundleArrow M (match i with | .pos => 1 | .neg => -1) [down V] := by
  refine (evalInGeom_fullTwist_singleton M i (down V)).trans ?_
  cases i with
  | pos => exact congrArg (cast (M.same _ _).symm) (ambientIsotopic_bundle_singleton 1 (down V)).isotopyClass_eq.symm
  | neg => exact congrArg (cast (M.same _ _).symm) (ambientIsotopic_bundle_singleton (-1) (down V)).isotopyClass_eq.symm

/-- An empty rotating block contains no bands. -/
theorem evalInGeom_fullTwist_nil (M : RibbonGraphCategoryData C) (i : CrossingSign) (n : ℤ) :
    M.evalInGeom (fullTwist i []) = bundleArrow M n [] := by
  have e : AmbientIsotopic (bundle n ([] : List (SignedColor C))).val (verticalTangle []).val := by
    apply BraidStrips.ambientIsotopic_of_band_charts (G := (bundle n ([] : List (SignedColor C))).val)
      (H := (verticalTangle []).val) AmbientIsotopy.refl (Equiv.refl _) rfl rfl rfl rfl
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  exact (M.vertical []).symm.trans (congrArg (cast (M.same [] []).symm) e.isotopyClass_eq.symm)

/-- Knowing the geometric full twist of each boundary block suffices for the
literal word relation, for every morphism between the corresponding objects. -/
theorem evalInGeom_belt_of_bundle (M : RibbonGraphCategoryData C)
    (hs : M.evalInGeom (fullTwist .neg s) = bundleArrow M (-1) s)
    (ht : M.evalInGeom (fullTwist .pos t) = bundleArrow M 1 t)
    (f : boundaryObject s ⟶ boundaryObject t) :
    M.evalInGeom ((fullTwist .neg s).comp ((ofGenerator (.coupon f)).comp (fullTwist .pos t))) =
      M.evalInGeom (.ofGenerator (.coupon f)) := by
  let := M.category
  change M.evalInGeom (fullTwist .neg s) ≫ M.evalInGeom (.ofGenerator (.coupon f)) ≫ M.evalInGeom (fullTwist .pos t) = _
  rw [hs,ht]
  simpa only [neg_neg] using bundle_coupon_belt M (-1) f

/-- The word belt with an attached downward strand on each side of the coupon. -/
theorem evalInGeom_singleton_belt (M : RibbonGraphCategoryData C) (V W : C)
    (f : boundaryObject [down V] ⟶ boundaryObject [down W]) :
    M.evalInGeom ((fullTwist .neg [down V]).comp ((ofGenerator (.coupon f)).comp (fullTwist .pos [down W]))) =
      M.evalInGeom (.ofGenerator (.coupon f)) :=
  evalInGeom_belt_of_bundle M (evalInGeom_fullTwist_down M .neg V) (evalInGeom_fullTwist_down M .pos W) f

/-- The word belt with the entire graph attached at a single downward output. -/
theorem evalInGeom_output_belt (M : RibbonGraphCategoryData C) (V : C)
    (f : boundaryObject [] ⟶ boundaryObject [down V]) :
    M.evalInGeom ((fullTwist .neg []).comp ((ofGenerator (.coupon f)).comp (fullTwist .pos [down V]))) =
      M.evalInGeom (.ofGenerator (.coupon f)) :=
  evalInGeom_belt_of_bundle M (evalInGeom_fullTwist_nil M .neg (-1)) (evalInGeom_fullTwist_down M .pos V) f

end

end Turaev94.RibbonGraphs.CouponBelt
