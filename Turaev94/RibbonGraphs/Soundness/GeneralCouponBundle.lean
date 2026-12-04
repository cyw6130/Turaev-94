/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CutStack
public import Turaev94.RibbonGraphs.Soundness.GeneralCoupon
import Turaev94.RibbonGraphs.Soundness.YangBaxterMotion
public import Turaev94.RibbonGraphs.RealizationProofs.InverseStacks

/-!
# Rigid turns of an ordered block of signed bands

Cut the cancelling ambient rotation at its planar middle collar. The lower
half is a geometric turn of every interval in the block about the same axis.
The upper half has the opposite winding. The complete stack carries the
original colors and directions.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponBelt

open Set CategoryTheory HeightStrip Twist
open scoped Topology

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

abbrev doubleBundle (n : ℤ) (s : List (SignedColor C)) :=
  (cancellationIsotopy n).mapColoredSurface (verticalTangle s).val (cancellationIsotopy_collared n)

private theorem double_chart (n : ℤ) (s : List (SignedColor C)) (i : Fin s.length) (u z : ℝ) :
    (((doubleBundle n s).surface.band i).param (u,z)) = rotate (cancellingAngle n z) (rectangleParam i (u,z)) := by
  change (cancellationIsotopy n).endpoint (rectangleParam i (u,z)) = _
  rw [cancellationIsotopy,rotationIsotopy_endpoint,rectangleParam_apply]

theorem double_height (n : ℤ) (s : List (SignedColor C)) (i : Fin s.length)
    (p : ℝ × ℝ) (_ : p ∈ unitSquare) : (((doubleBundle n s).surface.band i).param p).2.2 = p.2 := by
  obtain ⟨u,z⟩ := p
  rw [double_chart,rectangleParam_apply]
  rfl

private theorem cut_rotation (n : ℤ) {c : ℝ} (hc : c = 0 ∨ c = 1/2) :
    ∀ᶠ z in 𝓝 c, ∀ p, rotate (cancellingAngle n z) p = p := by
  rcases hc with rfl|rfl
  · filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)] with z hz p
    rw [cancellingAngle_lower n (by linarith),angle,crossingTime_bottom (by linarith),mul_zero,rotate_zero]
  · filter_upwards [Ioo_mem_nhds (show (3/8:ℝ) < 1/2 by norm_num) (show (1/2:ℝ) < 5/8 by norm_num)] with z hz p
    have h : cancellingAngle n z = n*(2*Real.pi) := by
      rw [cancellingAngle,angle,angle,crossingTime_top (by linarith [hz.1]),
        crossingTime_bottom (by linarith [hz.2]),mul_zero,mul_one,add_zero]
    rw [h]
    simpa only [zero_add,rotate_zero] using rotate_add_turns 0 n p

def bundleCut (n : ℤ) (s : List (SignedColor C)) (c : ℝ) (hc : c = 0 ∨ c = 1/2) :
    ColoredCut (doubleBundle n s) c s where
  slot := Equiv.refl _
  color i := by
    change (if strandStart s[i] = .top then .down (strandColor s[i]) else .up (strandColor s[i])) = s[i]
    cases s[i] <;> rfl
  collar := by
    filter_upwards [(cut_rotation n hc).filter_mono nhdsWithin_le_nhds] with z hz i u _
    exact (double_chart n s i u z).trans (hz _)

/-- The actual helically wound block in the lower or upper set of coupon attachments. -/
def bundle (n : ℤ) (s : List (SignedColor C)) : ColoredRibbonTangle C s s :=
  betweenCuts (doubleBundle n s) (double_height n s) (half .bottom)
    (bundleCut n s 0 (.inl rfl)) (bundleCut n s (1/2) (.inr rfl))

/-- The formula holds on the full width of each band and uses the common rotation axis. -/
theorem bundle_chart (n : ℤ) (s : List (SignedColor C)) (i : Fin s.length) (u z : ℝ) (hz : z ≤ 1) :
    (((bundle n s).val.surface.band i).param (u,z)) = rotate (angle n z) (rectangleParam i (u,z)) := by
  change (half .bottom).normalize (((doubleBundle n s).surface.band i).param (u,(half .bottom).height z)) = _
  rw [double_chart]
  have ht : (half .bottom).height z = z/2 := by dsimp [half,height]; ring
  rw [ht,cancellingAngle_lower n (by linarith),show 2*(z/2)=z by ring]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [rectangleParam_apply]
  change (half .bottom).unitHeight (z/2) = z
  rw [← ht,unitHeight_height]

/-- With one attachment a rigid block turn is the canonical helicoid with the same core direction. -/
theorem ambientIsotopic_bundle_singleton (n : ℤ) (a : SignedColor C) :
    AmbientIsotopic (bundle n [a]).val (Twist.coloredTangle n a).val := by
  apply BraidStrips.ambientIsotopic_of_band_charts (G := (bundle n [a]).val) (H := (Twist.coloredTangle n a).val)
    AmbientIsotopy.refl (Equiv.refl _) rfl rfl rfl rfl
  · intro i
    change Fin 1 at i
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    rfl
  · intro i
    change Fin 1 at i
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    rfl
  · intro i ⟨u,z⟩ hp
    change Fin 1 at i
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    change (((bundle n [a]).val.surface.band (0 : Fin 1)).param (u,z)) = Twist.param n (u,z)
    rw [bundle_chart _ _ _ _ _ hp.2.2,rectangleParam_apply]
    simp only [rotate,param,radius,sine,cosine,Fin.val_zero,Nat.cast_zero,zero_mul,sub_zero,add_zero]
    congr 2 <;> ring

private def bundleThrough (n : ℤ) (s : List (SignedColor C)) : ThroughBands (Fin s.length)
    (bundle n s).val.surface (bundle (-n) s).val.surface where
  lower := Equiv.refl _
  upper := Equiv.refl _
  paired i := ⟨i,rfl,rfl⟩
  seam _ := rfl
  free i := ⟨.bottom,by rintro ⟨_,he⟩; cases he⟩

/-- A relative ambient isotopy from the vertical block onto any decorated stack
of two opposite rigid turns. -/
theorem ambientIsotopic_bundle_inverse (n : ℤ) (s : List (SignedColor C))
    {K : ColoredRibbonSurface C s s}
    (S : StackedRepresentative (bundle n s).val (bundle (-n) s).val K) :
    AmbientIsotopic (verticalTangle s).val K := by
  apply ThroughBands.ambientIsotopic_vertical (G := (bundle n s).val) (H := (bundle (-n) s).val)
    (bundleThrough n s) S (cancellationIsotopy n) rfl rfl rfl rfl
  · exact fun _ ↦ rfl
  · rintro i ⟨u,z⟩ hp
    change (cancellationIsotopy n).endpoint (rectangleParam i (u,z/2)) =
      compressHeight 0 (((bundle n s).val.surface.band i).param (u,z))
    rw [bundle_chart _ _ _ _ _ hp.2.2,cancellationIsotopy,rotationIsotopy_endpoint,rectangleParam_apply,
      cancellingAngle_lower n (by linarith [hp.2.2]),show 2*(z/2)=z by ring,rectangleParam_apply]
    exact Prod.ext rfl (Prod.ext rfl (zero_add _).symm)
  · rintro i ⟨u,z⟩ hp
    change (cancellationIsotopy n).endpoint (rectangleParam i (u,1/2+z/2)) =
      compressHeight (1/2) (((bundle (-n) s).val.surface.band i).param (u,z))
    rw [bundle_chart _ _ _ _ _ hp.2.2,cancellationIsotopy,rotationIsotopy_endpoint,rectangleParam_apply,
      cancellingAngle_upper n (by linarith [hp.2.1]),rotate_add_turns,show 2*(1/2+z/2)-1=z by ring,rectangleParam_apply]
    rfl

/-- Opposite integer powers cancel for a block of any width and any strand orientations. -/
theorem bundle_comp_inverse (M : RibbonGraphCategoryData C) (n : ℤ) (s : List (SignedColor C)) :
    letI := M.category
    cast (M.same s s).symm (bundle n s).val.isotopyClass ≫
      cast (M.same s s).symm (bundle (-n) s).val.isotopyClass = 𝟙 (show RibbonGraphCat C from s) := by
  obtain ⟨K,⟨S⟩⟩ := (M.stack (bundle n s).val (bundle (-n) s).val).1
  exact ((M.stack _ _).2 K ⟨S⟩).symm.trans ((congrArg (cast (M.same s s).symm)
    (ambientIsotopic_bundle_inverse n s S).isotopyClass_eq.symm).trans (M.vertical s))

end

end Turaev94.RibbonGraphs.CouponBelt
