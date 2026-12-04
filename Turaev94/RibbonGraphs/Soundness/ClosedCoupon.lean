/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeometricModels
public import Turaev94.RibbonGraphs.Completeness.CouponBelt
public import Turaev94.RibbonGraphs.Completeness.CouponSlide
import Turaev94.RibbonGraphs.JuxtaposedSurface
import Turaev94.RibbonGraphs.Completeness.DepthTranslation

/-!
# Coupon moves at empty input and output

For a scalar coupon the two block crossings in the slide are identities.
Keep the passing band stationary and move the coupon into the opposite
depth lane. The shear of Figure I.3.1 then takes its whole chart from the
left juxtaposition to the right one. The belt has no attached bands.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponSlide

open CategoryTheory Set LateralPlacement ElementaryCoupon RibbonWord SignedColor
open scoped ContDiff

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (f : boundaryObject ([] : List (SignedColor C)) ⟶ boundaryObject ([] : List (SignedColor C)))
  (a : SignedColor C)

private theorem scalar_box (p : Space) (hp : p ∈ (coloredSurface [] [] f).surface.support) :
    p.1 ∈ Icc 0 2 ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc (1/3) (2/3) := by
  rcases hp with (h|h)|h
  · obtain ⟨i,_⟩ := mem_iUnion.mp h
    exact i.elim0
  · obtain ⟨i,_⟩ := mem_iUnion.mp h
    exact i.elim0
  · obtain ⟨_,h⟩ := mem_iUnion.mp h
    simpa [span] using (mem_couponBox 0 0 p).mp h

private theorem strand_box (p : Space) (hp : p ∈ (verticalTangle [a]).val.surface.support) :
    p.1 ∈ Icc (9/10:ℝ) (11/10) := by
  obtain ⟨⟨i,hi⟩,_⟩ := (mem_verticalPieces _ p).mp hp
  change Fin 1 at i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have bounds := hi.1
  norm_num at bounds
  exact bounds

private def bump := profile (1/4)
private theorem bump_smooth : ContDiff ℝ ∞ bump := by unfold bump profile; fun_prop
private theorem bump_on {z : ℝ} (hz : z ∈ Icc (1/3:ℝ) (2/3)) : bump z = 1 :=
  profile_middle (by norm_num) (by linarith [hz.1]) (by linarith [hz.2])
private theorem bump_off {z : ℝ} (hz : z ≤ 1/8 ∨ 1-1/8 ≤ z) : bump z = 0 := by
  rcases hz with h|h
  · exact profile_lower (by norm_num) (by linarith)
  · exact profile_upper (by norm_num) (by linarith)

private def scalarLeft : LateralPlacement (coloredSurface [] [] f).surface (verticalTangle [a]).val.surface where
  leftShift z := -2*bump z
  rightShift _ := 0
  left_smooth := contDiff_const.mul bump_smooth
  right_smooth := contDiff_const
  collars := ⟨1/8,by norm_num,fun z hz ↦ by simp [bump_off (.inl hz.2)],
    fun z hz ↦ by simp [bump_off (.inr hz.1)]⟩
  left_side p hp := by
    obtain ⟨hx,_,hz⟩ := scalar_box f p hp
    change p.1 + -2*bump p.2.2 < boundaryOffset 0 0 _ + 1/2
    simp [boundaryOffset,bump_on hz]
    linarith [hx.2]
  right_side p hp := by
    change boundaryOffset 0 0 _ + 1/2 < p.1+0
    simp [boundaryOffset]
    linarith [(strand_box a p hp).1]

private def scalarRight : LateralPlacement (verticalTangle [a]).val.surface (coloredSurface [] [] f).surface where
  leftShift _ := 0
  rightShift z := 1+bump z
  left_smooth := contDiff_const
  right_smooth := contDiff_const.add bump_smooth
  collars := ⟨1/8,by norm_num,fun z hz ↦ by simp [bump_off (.inl hz.2)],
    fun z hz ↦ by simp [bump_off (.inr hz.1)]⟩
  left_side p hp := by
    change p.1+0 < boundaryOffset 1 1 _ + 1/2
    simp [boundaryOffset]
    linarith [(strand_box a p hp).2]
  right_side p hp := by
    obtain ⟨hx,_,hz⟩ := scalar_box f p hp
    change boundaryOffset 1 1 _ + 1/2 < p.1+(1+bump p.2.2)
    simp [boundaryOffset,bump_on hz]
    linarith [hx.1]

private def excursion (k : ℝ) (side : ℝ → ℝ) (hs : ContDiff ℝ ∞ side) : DepthTranslation where
  offset p := k*side p.1*bump p.2
  smooth := (contDiff_const.mul (hs.comp contDiff_fst)).mul (bump_smooth.comp contDiff_snd)
  collars := ⟨1/8,by norm_num,fun _ _ hz ↦ by simp [bump_off (hz.imp LT.lt.le LT.lt.le)]⟩

private def leftMask (x : ℝ) := 1-Real.smoothTransition (2*x)
private def rightMask (x : ℝ) := Real.smoothTransition (2*x-3)
private theorem smooth_leftMask : ContDiff ℝ ∞ leftMask := by unfold leftMask; fun_prop
private theorem smooth_rightMask : ContDiff ℝ ∞ rightMask := by unfold rightMask; fun_prop

private def scalarMotion (sign : CrossingSign) :=
  ((excursion (-lane sign) leftMask smooth_leftMask).isotopy.trans (isotopy 0 0 sign)).trans
    (excursion (lane sign) rightMask smooth_rightMask).isotopy

private theorem scalarMotion_strand (sign : CrossingSign) {p : Space}
    (hx : p.1 ∈ Icc (9/10:ℝ) (11/10)) (hy : p.2.1 = 0) : (scalarMotion sign).endpoint p = p := by
  have hl : leftMask p.1 = 0 := by
    rw [leftMask,Real.smoothTransition.one_of_one_le (by linarith [hx.1])]; ring
  have hr : rightMask p.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])
  have e (k) (m) (hm) (hz : m p.1 = 0) : (excursion k m hm).isotopy.endpoint p = p := by
    change (p.1,p.2.1 + 1*(k*m p.1*bump p.2.2),p.2.2) = p
    simp [hz]
  change (excursion _ _ _).isotopy.endpoint ((isotopy 0 0 sign).forward (1,(excursion _ _ _).isotopy.endpoint p)) = p
  rw [e _ _ _ hl,forward_plane _ _ _ _ hy,e _ _ _ hr]

private theorem scalarMotion_coupon (sign : CrossingSign) {x z : ℝ}
    (hx : x ∈ Icc (0:ℝ) 2) (hz : z ∈ Icc (1/3:ℝ) (2/3)) :
    (scalarMotion sign).endpoint (x-2,0,z) = (x+2,0,z) := by
  have hl : leftMask (x-2) = 1 := by
    rw [leftMask,Real.smoothTransition.zero_of_nonpos (by linarith [hx.2])]; ring
  have hr : rightMask (x+2) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hx.1])
  have lo : (excursion (-lane sign) leftMask smooth_leftMask).isotopy.endpoint (x-2,0,z) =
      (x-2,-lane sign,z) := by
    change (_,0+1*((-lane sign)*leftMask (x-2)*bump z),_) = _
    rw [hl,bump_on hz]; simp
  have move : (isotopy 0 0 sign).endpoint (x-2,-lane sign,z) = (x+2,-lane sign,z) := by
    rw [AmbientIsotopy.endpoint,forward_apply]
    have before : horizontal 0 0 false z = -2 := by simp [horizontal,traverse,
      crossingTime_bottom (show 3*z-2 ≤ 1/4 by linarith [hz.2])]
    have after : horizontal 0 0 true z = 2 := by
      simp [horizontal,traverse,span,crossingTime_top (show 3/4 ≤ 3*z by linarith [hz.1])]
    change (x-2 + 1*((horizontal 0 0 false z-horizontal 0 0 true z)*(lane sign * -lane sign)),_,_) = _
    rw [before,after,mul_neg,lane_sq]
    exact Prod.ext (by dsimp; ring) rfl
  change (excursion _ _ _).isotopy.endpoint ((isotopy 0 0 sign).endpoint
    ((excursion _ _ _).isotopy.endpoint (x-2,0,z))) = _
  rw [lo,move]
  change (_,-lane sign + 1*(lane sign*rightMask (x+2)*bump z),_) = _
  rw [hr,bump_on hz]; simp

private theorem scalar_band (sign : CrossingSign) (i : Fin 1) :
    EqOn ((scalarMotion sign).endpoint ∘ ((scalarLeft f a).coloredSurface.surface.band i).param)
      ((scalarRight f a).coloredSurface.surface.band i).param unitSquare := by
  let P := scalarLeft f a
  let Q := scalarRight f a
  let I := scalarMotion sign
  intro p hp
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine (congrArg I.endpoint (P.rightInclusion.band (0 : Fin 1) p hp)).trans ?_
  refine Eq.trans ?_ (Q.leftInclusion.band (0 : Fin 1) p hp).symm
  let q := (((verticalTangle [a]).val.surface.band (0 : Fin 1)).param p)
  have mem : q ∈ (verticalTangle [a]).val.surface.support :=
    .inl (.inl (mem_iUnion.mpr ⟨(0 : Fin 1),⟨p,hp,rfl⟩⟩))
  have sh : lateralShift (fun _ ↦ 0) q = q := Prod.ext (add_zero _) rfl
  change I.endpoint (lateralShift (fun _ ↦ 0) q) = lateralShift (fun _ ↦ 0) q
  rw [sh]
  exact scalarMotion_strand sign (strand_box a q mem) ((mem_verticalPieces _ q).mp mem).1.choose_spec.2.1

private theorem scalar_coupon (sign : CrossingSign) (q : Fin 1) :
    EqOn ((scalarMotion sign).endpoint ∘ ((scalarLeft f a).coloredSurface.surface.coupon q).param)
      ((scalarRight f a).coloredSurface.surface.coupon q).param unitSquare := by
  let P := scalarLeft f a
  let Q := scalarRight f a
  let I := scalarMotion sign
  intro p hp
  obtain rfl : q = 0 := Subsingleton.elim _ _
  refine (congrArg I.endpoint (P.leftInclusion.coupon (0 : Fin 1) p hp)).trans ?_
  refine Eq.trans ?_ (Q.rightInclusion.coupon (0 : Fin 1) p hp).symm
  let w := ((coloredSurface [] [] f).surface.coupon (0 : Fin 1)).param p
  obtain ⟨hx,hy,hz⟩ := scalar_box f w (.inr (mem_iUnion.mpr ⟨(0 : Fin 1),⟨p,hp,rfl⟩⟩))
  change I.endpoint (w.1 + -2*bump w.2.2,w.2.1,w.2.2) = (w.1+(1+bump w.2.2),w.2.1,w.2.2)
  rw [hy,bump_on hz]
  simpa only [mul_one,show w.1 + -2 = w.1-2 by ring,show (1:ℝ)+1=2 by norm_num]
    using scalarMotion_coupon sign hx hz

private theorem scalarMatching (sign : CrossingSign) :
    AmbientIsotopic (scalarLeft f a).coloredSurface (scalarRight f a).coloredSurface := by
  let P := scalarLeft f a
  let Q := scalarRight f a
  let L := P.coloredSurface
  let I := scalarMotion sign
  refine ⟨I,⟨{
    bands := Equiv.refl _, annuli := Equiv.refl _, coupons := Equiv.refl _
    band_surface := fun i ↦ I.image_orientedSupport (fun p hp ↦ L.surface.in_slab p
      (.inl (.inl (mem_iUnion.mpr ⟨i,hp⟩)))) (scalar_band f a sign i)
    band_bases := fun i ↦ ⟨Equiv.refl _,by change Fin 1 at i; fin_cases i; rfl,
      fun e ↦ SmoothPatch.image_base_of_endpoint (scalar_band f a sign i) e⟩
    band_color := fun i ↦ by change Fin 1 at i; fin_cases i; rfl
    annulus_surface := fun i ↦ i.elim0, annulus_direction := fun i ↦ i.elim0, annulus_color := fun i ↦ i.elim0
    coupon_surface := fun i ↦ I.image_orientedSupport (fun p hp ↦ L.surface.in_slab p
      (.inr (mem_iUnion.mpr ⟨i,hp⟩))) (scalar_coupon f a sign i)
    coupon_bases := fun i e ↦ SmoothPatch.image_base_of_endpoint (scalar_coupon f a sign i) e
    coupon_attachments := fun i e ↦ by change Fin 1 at i; fin_cases i; cases e <;> rfl
    coupon_boundary := fun i e ↦ by
      change Fin 1 at i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (P.leftInclusion.boundary (0 : Fin 1) e).symm.trans (Q.rightInclusion.boundary (0 : Fin 1) e)
    coupon_color := ?_ }⟩⟩
  intro i
  change Fin 1 at i
  fin_cases i
  exact (P.leftInclusion.color (0 : Fin 1)).symm.trans (Q.rightInclusion.color (0 : Fin 1))

/-- Both depth choices of the slide preserve evaluation for a nullary coupon. -/
theorem evalInGeom_scalar (M : RibbonGraphCategoryData C) (sign : CrossingSign) (V : C) :
    letI := M.category
    letI := M.monoidal
    let eval := @evalInGeom C _ _ _ (RibbonGraphCat C) _ _ (fun s ↦ s) M.same M.append
    eval ((crossRight sign (down V) []).comp ((ofGenerator (.coupon f)).tensor (.id [down V]))) =
      eval (((RibbonWord.id [down V]).tensor (ofGenerator (.coupon f))).comp (crossRight sign (down V) [])) := by
  let A := down V
  let c := RibbonGenerator.coupon f
  let P := scalarLeft f A
  let Q := scalarRight f A
  have l : GeometricModel ((ofGenerator c).tensor (.id [A])) P.coloredSurface :=
    .tensor (.generator c) (.vertical _) ⟨P.juxtaposition⟩
  have h : GeometricModel ((RibbonWord.id [A]).tensor (ofGenerator c)) Q.coloredSurface :=
    .tensor (.vertical _) (.generator c) ⟨Q.juxtaposition⟩
  let : Category.{max u v} (RibbonGraphCat C) := M.category
  let : MonoidalCategory (RibbonGraphCat C) := M.monoidal
  change 𝟙 (show RibbonGraphCat C from [A]) ≫ evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append
    ((ofGenerator c).tensor (.id [A])) =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append ((RibbonWord.id [A]).tensor (ofGenerator c)) ≫ 𝟙 _
  refine (@Category.id_comp (RibbonGraphCat C) M.category _ _ _).trans (Eq.trans ?_
    (@Category.comp_id (RibbonGraphCat C) M.category _ _ _).symm)
  exact (l.evalInGeom_eq M).trans ((congrArg (cast (M.same _ _).symm)
    (scalarMatching f A sign).isotopyClass_eq).trans (h.evalInGeom_eq M).symm)

/-- With empty boundaries both block twists are identities and the geometric endpoint
is the full belt deformation of the same labeled coupon. -/
theorem _root_.Turaev94.RibbonGraphs.CouponBelt.evalInGeom_scalar_eq_belt (M : RibbonGraphCategoryData C) :
    letI := M.category
    letI := M.monoidal
    evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append
      ((fullTwist .neg []).comp ((ofGenerator (.coupon f)).comp (fullTwist .pos []))) =
        cast (M.same [] []).symm (CouponBelt.surface f (-1)).isotopyClass := by
  let : Category.{max u v} (RibbonGraphCat C) := M.category
  let : MonoidalCategory (RibbonGraphCat C) := M.monoidal
  change 𝟙 (show RibbonGraphCat C from []) ≫
    (cast (M.same [] []).symm (coloredSurface [] [] f).isotopyClass ≫ 𝟙 _) = _
  rw [CouponBelt.belt_isotopyClass_eq]
  exact (Category.id_comp _).trans (@Category.comp_id (RibbonGraphCat C) M.category _ _ _)

/-- The belt relation on a scalar coupon, expressed in the two generator words. -/
theorem _root_.Turaev94.RibbonGraphs.CouponBelt.evalInGeom_scalar (M : RibbonGraphCategoryData C) :
    letI := M.category
    letI := M.monoidal
    let eval := @evalInGeom C _ _ _ (RibbonGraphCat C) _ _ (fun s ↦ s) M.same M.append
    eval ((fullTwist .neg []).comp ((ofGenerator (.coupon f)).comp (fullTwist .pos []))) =
      eval (ofGenerator (.coupon f)) :=
  (CouponBelt.evalInGeom_scalar_eq_belt f M).trans (congrArg (cast (M.same [] []).symm)
    (CouponBelt.belt_isotopyClass_eq f))

end

end Turaev94.RibbonGraphs.CouponSlide
