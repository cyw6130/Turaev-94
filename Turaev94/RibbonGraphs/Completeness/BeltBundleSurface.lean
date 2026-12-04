/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponAxisTurn
public import Turaev94.RibbonGraphs.Completeness.BeltBundleSlicing
import Turaev94.RibbonGraphs.RealizationProofs.TwistProjection
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Blackboard representatives of spatial coupon belts

The raw rotating bands need a change of representative before slicing. In an
isolated padded coupon layer the two collared motions giving the height profile
identify its class with the padded elementary layer. This gives a blackboard
representative of that class and both readings modulo the coupon relations.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory StandardProjection RibbonWord Real Set
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

namespace CouponFrame

/-- The localized height profile on the incident bands, the fixed material coupon,
and a sliced representative of that very endpoint class in vertical context. -/
theorem exists_sliced_height_belt (n : ℤ) (f : boundaryObject s ⟶ boundaryObject t)
    (l r : List (SignedColor C)) {A : ColoredRibbonSurface C (l ++ s) (l ++ t)}
    {G : ColoredRibbonSurface C ((l ++ s) ++ r) ((l ++ t) ++ r)}
    (left : IsJuxtaposition (verticalTangle l).val (ElementaryCoupon.coloredSurface s t f) A)
    (right : IsJuxtaposition A (verticalTangle r).val G)
    (q : Fin G.surface.coupons) (c : FrameSpace) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ρ < c 2 ∧ c 2 < 1-ρ)
    (localized : ∀ p ∈ (G.surface.coupon q).support, ‖coordinates p-c‖ ≤ ρ/2) :
    ∃ (I J : AmbientIsotopy) (hI : I.Collared) (hJ : J.Collared),
      let H := J.mapColoredSurface (I.mapColoredSurface G hI) hJ
      (∀ b x, let v := coordinates ((G.surface.band b).param x) - c
        let θ := CouponBelt.beltAngle n ((v 2/ρ+1)/2)
        horizontalRadiusSq v ≤ (ρ/2)^2 → (H.surface.band b).param x =
          ambientPoint (c + WithLp.toLp 2 ![v 0*cos θ-v 1*sin θ,v 0*sin θ+v 1*cos θ,v 2])) ∧
      (∀ x ∈ unitSquare, (H.surface.coupon q).param x = (G.surface.coupon q).param x) ∧
      ∃ (K : ColoredRibbonSurface C ((l ++ s) ++ r) ((l ++ t) ++ r))
        (D : StandardProjection K) (d : D.SlicedProjection), d.realization = H.isotopyClass ∧
        WordEquiv true d.readWord (((RibbonWord.id l).tensor ((fullTwistPower n s).comp
          ((ofGenerator (.coupon f)).comp (fullTwistPower (-n) t)))).tensor (.id r)) ∧
        WordEquiv true d.readWord (((RibbonWord.id l).tensor (ofGenerator (.coupon f))).tensor (.id r)) := by
  obtain ⟨I,J,hI,hJ,_,_,bands,coupon⟩ := exists_height_belt_surface G q n c hρ hc localized
  obtain ⟨K,D,d,eq,read⟩ := (ElementaryCoupon.slicing f).exists_sliced_vertical_context l r
  have cls := (I.ambientIsotopic_mapColoredSurface G hI).isotopyClass_eq.trans
    (J.ambientIsotopic_mapColoredSurface _ hJ).isotopyClass_eq
  have original := read.allow_coupons.trans (((WordEquiv.refl _).tensor
    (ElementaryCoupon.slicing_readWord f true)).tensor (.refl _))
  refine ⟨I,J,hI,hJ,bands,coupon,K,D,d,?_,original.trans ?_,original⟩
  · apply eq.trans
    apply Eq.trans _ cls
    rw [right.isotopyClass_eq_juxtapose,left.isotopyClass_eq_juxtapose]
    rfl
  · exact (((WordEquiv.refl _).tensor (WordEquiv.coupon_belt_int n f)).tensor (.refl _)).symm

end CouponFrame

namespace CouponBelt

private theorem not_blackboard_turn (P : SmoothPatch) (B : FlatBox) {n : ℤ} (hn : n ≠ 0)
    (chart : ∀ u z, z ∈ Icc (0 : ℝ) 1 →
      P.param (u,z) = Twist.rotate (Twist.angle n z) (B.point (u,z))) : ¬ P.IsBlackboard := by
  obtain ⟨z,hz,hcos⟩ := Twist.exists_cosine_eq_neg_one hn
  let p : ℝ × ℝ := (0,z)
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  let w := B.right - B.left
  let h := B.top - B.bottom
  let x (q : ℝ × ℝ) := B.left + w*q.1 - 1
  let model (q : ℝ × ℝ) : Space :=
    (1+x q*Twist.cosine n q.2, x q*Twist.sine n q.2, B.bottom+h*q.2)
  have eq : EqOn P.param model unitSquare := by
    intro q hq
    rw [chart q.1 q.2 hq.2, FlatBox.point_apply]
    simp [Twist.rotate, model, x, w, h, Twist.cosine, Twist.sine]
  have hp : p ∈ unitSquare := ⟨⟨le_rfl,zero_le_one⟩,hz⟩
  have ud : UniqueDiffWithinAt ℝ unitSquare p := (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) p hp
  have hx : HasFDerivAt x (w • dx) p :=
    ((dx.hasFDerivAt.const_mul w).const_add B.left).sub_const 1
  have col (g : ℝ → ℝ) (smooth : Differentiable ℝ g) :=
    hx.mul ((smooth p.2).hasDerivAt.comp_hasFDerivAt p dz.hasFDerivAt)
  have jac := ((col _ ((Twist.smooth_cosine n).differentiable (by decide))).const_add 1).prodMk
    ((col _ ((Twist.smooth_sine n).differentiable (by decide))).prodMk
      ((dz.hasFDerivAt.const_mul h).const_add B.bottom))
  have derivModel : HasFDerivAt model _ p := jac
  have df := fderivWithin_congr' (𝕜 := ℝ) eq hp
  rw [fderivWithin_eq_fderiv ud (P.smooth.differentiable (by decide) p),
    derivModel.hasFDerivWithinAt.fderivWithin ud] at df
  intro black
  have pos := black p hp
  rw [df] at pos
  simp [pictureArea, picture, dx, dz, p, hcos] at pos
  nlinarith only [pos,mul_pos (sub_pos.mpr B.width_pos) (sub_pos.mpr B.height_pos)]

/-- A nonzero belt on an elementary coupon with at least one incident band
has no standard projection in the given material parametrization. -/
theorem not_nonempty_standardProjection_of_turn (f : boundaryObject s ⟶ boundaryObject t)
    {n : ℤ} (hn : n ≠ 0) (incident : Nonempty (Fin s.length ⊕ Fin t.length)) :
    ¬ Nonempty (StandardProjection (surface f n)) := by
  rintro ⟨D⟩
  obtain ⟨i | j⟩ := incident
  · exact not_blackboard_turn _ _ hn (lower_band_chart f n i) (D.band_blackboard _)
  · exact not_blackboard_turn _ _ (neg_ne_zero.mpr hn) (upper_band_chart f n j) (D.band_blackboard _)

end CouponBelt

end Turaev94.RibbonGraphs
