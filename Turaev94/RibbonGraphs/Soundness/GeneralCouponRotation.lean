/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeneralCouponAttachments
public import Turaev94.RibbonGraphs.Soundness.GeneralCouponStack

/-!
# Simultaneous rotations below and above a coupon

The binary stack puts the input bundle in the lower half, the coupon
graph in the third quarter and the output bundle in the last quarter.
The relative ambient rotation is stationary at its endpoint throughout
the whole middle graph, including all its ordered attachment intervals.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponBelt

open Set CategoryTheory HeightStrip Twist RibbonWord

noncomputable section

def stackAngle (n : ℤ) (z : ℝ) := angle n (2*z) + angle (-n) (4*z-3)

theorem stackAngle_collar (n : ℤ) {z : ℝ} (h : z ≤ 1/16 ∨ 1-1/16 ≤ z) :
    stackAngle n z = 0 := by
  rcases h with h|h
  · rw [stackAngle,angle,angle,crossingTime_bottom (by linarith),crossingTime_bottom (by linarith)]
    ring
  · rw [stackAngle,angle,angle,crossingTime_top (by linarith),crossingTime_top (by linarith)]
    push_cast
    ring

def stackIsotopy (n : ℤ) : AmbientIsotopy := rotationIsotopy (stackAngle n)
  (((smooth_angle n).comp (contDiff_const.mul contDiff_id)).add
    ((smooth_angle (-n)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  (stackAngle_collar _ (.inl (by norm_num))) (stackAngle_collar _ (.inr (by norm_num)))

theorem stackIsotopy_endpoint (n : ℤ) (p : Space) :
    (stackIsotopy n).endpoint p = rotate (stackAngle n p.2.2) p := by
  change rotate (1*stackAngle n p.2.2) p = _
  rw [one_mul]

theorem stackIsotopy_collared (n : ℤ) : (stackIsotopy n).Collared := by
  refine ⟨1/16,by norm_num,fun p hp ↦ ?_⟩
  rw [stackIsotopy_endpoint,stackAngle_collar _ (hp.imp LT.lt.le LT.lt.le),rotate_zero]

theorem stackIsotopy_middle (n : ℤ) (p : Space) (hp : p ∈ slab) :
    (stackIsotopy n).endpoint (compressHeight (1/2) (compressHeight 0 p)) =
      compressHeight (1/2) (compressHeight 0 p) := by
  rw [stackIsotopy_endpoint]
  have hz : p.2.2 ∈ Icc (0:ℝ) 1 := hp
  have e : stackAngle n (1/2+(0+p.2.2/2)/2) = n*(2*Real.pi) := by
    rw [stackAngle,angle,angle,crossingTime_top (by linarith [hz.1]),
      crossingTime_bottom (by linarith [hz.2]),mul_one,mul_zero,add_zero]
  change rotate (stackAngle n (1/2+(0+p.2.2/2)/2)) _ = _
  rw [e]
  simpa only [zero_add,rotate_zero] using rotate_add_turns 0 n (compressHeight (1/2) (compressHeight 0 p))

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)}

theorem bundle_zero_chart (s : List (SignedColor C)) (i : Fin s.length) (u z : ℝ) (hz : z ≤ 1) :
    (((bundle 0 s).val.surface.band i).param (u,z)) = rectangleParam i (u,z) := by
  rw [bundle_chart _ _ _ _ _ hz]
  simp [angle,rotate_zero]

theorem stackIsotopy_input (n : ℤ) (s : List (SignedColor C)) (i : Fin s.length) (p : ℝ × ℝ)
    (hp : p ∈ unitSquare) :
    (stackIsotopy n).endpoint (compressHeight 0 (((bundle 0 s).val.surface.band i).param p)) =
      compressHeight 0 (((bundle n s).val.surface.band i).param p) := by
  obtain ⟨u,z⟩ := p
  rw [stackIsotopy_endpoint,bundle_zero_chart _ _ _ _ hp.2.2,bundle_chart _ _ _ _ _ hp.2.2,
    rectangleParam_apply]
  have e : stackAngle n (z/2) = angle n z := by
    have low : angle (-n) (4*(z/2)-3) = 0 := by rw [angle,crossingTime_bottom (by linarith [hp.2.2]),mul_zero]
    rw [stackAngle,low,add_zero,show 2*(z/2) = z by ring]
  simp only [compressHeight,zero_add,e,rotate]

theorem stackIsotopy_output (n : ℤ) (s : List (SignedColor C)) (i : Fin s.length) (p : ℝ × ℝ)
    (hp : p ∈ unitSquare) :
    (stackIsotopy n).endpoint (compressHeight (1/2) (compressHeight (1/2) (((bundle 0 s).val.surface.band i).param p))) =
      compressHeight (1/2) (compressHeight (1/2) (((bundle (-n) s).val.surface.band i).param p)) := by
  obtain ⟨u,z⟩ := p
  rw [stackIsotopy_endpoint,bundle_zero_chart _ _ _ _ hp.2.2,bundle_chart _ _ _ _ _ hp.2.2,
    rectangleParam_apply]
  have e : stackAngle n (1/2+(1/2+z/2)/2) = angle (-n) z + n*(2*Real.pi) := by
    have high : angle n (2*(1/2+(1/2+z/2)/2)) = n*(2*Real.pi) := by
      rw [angle,crossingTime_top (by linarith [hp.2.1]),mul_one]
    rw [stackAngle,high,show 4*(1/2+(1/2+z/2)/2)-3=z by ring,add_comm]
  dsimp only [compressHeight]
  rw [e,rotate_add_turns]
  rfl

/-- A right-associated binary assembly with rigid turns and a common middle graph. -/
structure TurnStack (G : ColoredRibbonSurface C s t) (n : ℤ) where
  upper : ColoredRibbonSurface C s t
  whole : ColoredRibbonSurface C s t
  output : StackedRepresentative G (bundle (-n) t).val upper
  input : StackedRepresentative (bundle n s).val upper whole

namespace TurnStack

variable {G : ColoredRibbonSurface C s t} {n : ℤ} (S : TurnStack G n)

def bands : Fin G.surface.bands ≃ Fin S.whole.surface.bands :=
  (OutputBundle.bands (-n) G S.output).trans (InputBundle.bands n S.upper S.input)

def coupons : Fin G.surface.coupons ≃ Fin S.whole.surface.coupons :=
  ((Equiv.sumEmpty _ (Fin 0)).symm.trans S.output.coupons).trans
    ((Equiv.emptySum (Fin 0) _).symm.trans S.input.coupons)

theorem coupon_index (q : Fin G.surface.coupons) :
    S.coupons q = S.input.coupons (.inr (S.output.coupons (.inl q))) := rfl

theorem band_color (i : Fin G.surface.bands) :
    S.whole.bandColor (S.bands i) = G.bandColor i :=
  (InputBundle.band_color n S.upper S.input _).trans (OutputBundle.band_color (-n) G S.output _)

theorem no_annuli (he : G.surface.annuli = 0) : IsEmpty (Fin S.whole.surface.annuli) := by
  refine ⟨fun i ↦ ?_⟩
  obtain ⟨(j|k)|q,rfl⟩ := S.input.annuli.surjective i
  · exact j.elim0
  · obtain ⟨(j|k)|q,rfl⟩ := S.output.annuli.surjective k
    · exact (j.cast he).elim0
    · exact k.elim0
    · exact OutputBundle.not_closed (-n) G q.val q.property
  · exact InputBundle.not_closed n S.upper q.val q.property

theorem band_orientation (b : Fin G.surface.bands) :
    (S.whole.surface.band (S.bands b)).orientedSupport =
    (compressTangent (1/2) '' (compressTangent 0 '' (G.surface.band b).orientedSupport) ∪
      ⋃ (i : Fin t.length) (_ : (G.surface.ends.symm (.output i)).1 = b),
        compressTangent (1/2) '' (compressTangent (1/2) '' ((bundle (-n) t).val.surface.band i).orientedSupport)) ∪
      ⋃ (i : Fin s.length) (_ : (G.surface.ends.symm (.input i)).1 = b),
        compressTangent 0 '' ((bundle n s).val.surface.band i).orientedSupport := by
  change (S.whole.surface.band (InputBundle.bands n S.upper S.input (OutputBundle.bands (-n) G S.output b))).orientedSupport = _
  rw [InputBundle.band_orientation,OutputBundle.band_orientation,image_union]
  simp only [image_iUnion,OutputBundle.input_band (-n) G S.output,EmbeddingLike.apply_eq_iff_eq]

end TurnStack

end

end Turaev94.RibbonGraphs.CouponBelt
