/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeight
public import Turaev94.RibbonGraphs.JuxtaposedSurface

/-!
# Lateral placements preserving flat coupons

At interior levels a placement can translate each input by a constant. Near
the boundary planes it interpolates with the original placement, moving the
left support only farther left and the right support only farther right.
Consequently a flat coupon stays rectangular over its full closed height interval.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection
open scoped ContDiff

noncomputable section

namespace LateralPlacement

/-- Choose constant lateral translations throughout a prescribed interior slab. -/
theorem exists_constant_on_middle {G : RibbonSurface k l} {H : RibbonSurface m n}
    (P : LateralPlacement G H) (d : ℝ) (hd : 0 < d) :
    ∃ (Q : LateralPlacement G H) (L R : ℝ),
      (∀ z ∈ Icc d (1-d), Q.leftShift z = L ∧ Q.rightShift z = R) := by
  obtain ⟨L,hL⟩ := isCompact_Icc.bddBelow_image (K := Icc (0:ℝ) 1)
    (f := P.leftShift) P.left_smooth.continuous.continuousOn
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image (K := Icc (0:ℝ) 1)
    (f := P.rightShift) P.right_smooth.continuous.continuousOn
  let blend (f : ℝ → ℝ) (c z : ℝ) := f z + (c-f z)*profile d z
  have smooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) : ContDiff ℝ ∞ (blend f c) := by
    have hp : ContDiff ℝ ∞ (profile d) := by unfold profile; fun_prop
    exact hf.add ((contDiff_const.sub hf).mul hp)
  obtain ⟨δ,hδ,hl,hr⟩ := P.collars
  refine ⟨{leftShift := blend P.leftShift L
           rightShift := blend P.rightShift R
           left_smooth := smooth _ P.left_smooth _
           right_smooth := smooth _ P.right_smooth _
           collars := ?_,left_side := ?_,right_side := ?_},L,R,?_⟩
  · refine ⟨min δ (d/2),lt_min hδ (by linarith),?_,?_⟩
    · intro z hz
      obtain ⟨a,b⟩ := hl z ⟨hz.1,hz.2.trans (min_le_left ..)⟩
      simp [blend,profile_lower hd (hz.2.trans (min_le_right ..)),a,b]
    · intro z hz
      have ha : 1-δ ≤ z := by linarith [hz.1,min_le_left δ (d/2)]
      have hb : 1-d/2 ≤ z := by linarith [hz.1,min_le_right δ (d/2)]
      obtain ⟨a,b⟩ := hr z ⟨ha,hz.2⟩
      simp [blend,profile_upper hd hb,a,b]
  · intro p hp
    have b := hL (mem_image_of_mem P.leftShift (G.in_slab p hp))
    have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) (profile_nonneg d p.2.2)
    have he := P.left_side p hp
    change p.1 + (P.leftShift p.2.2 + _) < _
    change p.1 + P.leftShift p.2.2 < _ at he
    linarith
  · intro p hp
    have b := hR (mem_image_of_mem P.rightShift (H.in_slab p hp))
    have h := mul_nonneg (sub_nonneg.mpr b) (profile_nonneg d p.2.2)
    have he := P.right_side p hp
    change _ < p.1 + (P.rightShift p.2.2 + _)
    change _ < p.1 + P.rightShift p.2.2 at he
    linarith
  · intro z hz
    simp [blend,profile_middle hd hz.1 hz.2]

end LateralPlacement

/-- Horizontal translation of a coupon frame, preserving both distinguished heights. -/
def CouponFrame.translate (F : CouponFrame) (x : ℝ) : CouponFrame :=
  {F with left := F.left+x, right := F.right+x, width_pos := by linarith [F.width_pos]}

theorem CouponFrame.realizes_shear {F : CouponFrame} {B : Coupon} (h : F.Realizes B)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (x : ℝ) (hx : ∀ z ∈ Icc F.bottom F.top, a z = x) :
    (F.translate x).Realizes (B.shear ha) := by
  constructor
  · rw [show (B.shear ha).support = lateralShift a '' B.support from SmoothPatch.shear_support B.toSmoothPatch ha,h.1]
    ext p
    obtain ⟨w,y,z⟩ := p
    rw [LateralPlacement.mem_shifted_image]
    change ((w-a z ∈ Icc F.left F.right ∧ z ∈ Icc F.bottom F.top) ∧ y = F.depth) ↔
      ((w ∈ Icc (F.left+x) (F.right+x) ∧ z ∈ Icc F.bottom F.top) ∧ y = F.depth)
    constructor <;> rintro ⟨⟨⟨hl,hr⟩,hz⟩,hy⟩ <;> rw [hx z hz] at * <;>
      exact ⟨⟨⟨by linarith,by linarith⟩,hz⟩,hy⟩
  · intro e
    rw [show (B.shear ha).base e = lateralShift a '' B.base e from SmoothPatch.shear_base B.toSmoothPatch ha e, h.2 e]
    ext p
    obtain ⟨w,y,z⟩ := p
    rw [LateralPlacement.mem_shifted_image]
    have hb : F.baseHeight e ∈ Icc F.bottom F.top := by
      cases e
      exacts [left_mem_Icc.mpr F.height_pos.le,right_mem_Icc.mpr F.height_pos.le]
    have hh : (F.translate x).baseHeight e = F.baseHeight e := by cases e <;> rfl
    change (w-a z ∈ Icc F.left F.right ∧ y = F.depth ∧ z = F.baseHeight e) ↔
      (w ∈ Icc (F.left+x) (F.right+x) ∧ y = F.depth ∧ z = (F.translate x).baseHeight e)
    rw [hh]
    constructor <;> rintro ⟨⟨hl,hr⟩,hy,rfl⟩ <;> rw [hx _ hb] at * <;>
      exact ⟨⟨by linarith,by linarith⟩,hy,rfl⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}

private theorem coupon_margin (D : StandardProjection G) : ∃ d > 0, ∀ q,
    Icc (D.frame q).bottom (D.frame q).top ⊆ Icc d (1-d) := by
  let f (q : Fin G.surface.coupons) := min (D.frame q).bottom (1-(D.frame q).top)
  obtain ⟨d,hd,hm⟩ := (Set.finite_range f).isCompact.exists_forall_le' continuous_id.continuousOn
    (by rintro _ ⟨q,rfl⟩; obtain ⟨hl,hr⟩ := Event.heights_interior D (e := .coupon q) trivial
        exact lt_min hl.1 (sub_pos.mpr hr.2))
  refine ⟨d,hd,fun q z hz ↦ ?_⟩
  have h : d ≤ f q := hm _ (mem_range_self _)
  exact ⟨(h.trans (min_le_left ..)).trans hz.1, by linarith [h.trans (min_le_right ..),hz.2]⟩

/-- Both complete families of embedded coupon rectangles admit one lateral placement
retaining their flat frames. -/
theorem exists_coupon_preserving_placement (D : StandardProjection G) (E : StandardProjection H) :
    ∃ (P : LateralPlacement G.surface H.surface) (L R : ℝ),
      (∀ q, ((D.frame q).translate L).Realizes ((G.surface.coupon q).shear P.left_smooth)) ∧
      ∀ q, ((E.frame q).translate R).Realizes ((H.surface.coupon q).shear P.right_smooth) := by
  obtain ⟨d,hd,h⟩ := coupon_margin D
  obtain ⟨e,he,k⟩ := coupon_margin E
  obtain ⟨P⟩ := LateralPlacement.nonempty G.surface H.surface
  obtain ⟨Q,L,R,hQ⟩ := P.exists_constant_on_middle (min d e) (lt_min hd he)
  have inc {x y : ℝ} (le : x ≤ y) : Icc y (1-y) ⊆ Icc x (1-x) :=
    fun _ hz ↦ ⟨le.trans hz.1,hz.2.trans (sub_le_sub_left le 1)⟩
  exact ⟨Q,L,R,fun q ↦ CouponFrame.realizes_shear (D.flat q) Q.left_smooth L
    (fun z hz ↦ (hQ z (inc (min_le_left ..) (h q hz))).1),fun q ↦ CouponFrame.realizes_shear (E.flat q) Q.right_smooth R
    (fun z hz ↦ (hQ z (inc (min_le_right ..) (k q hz))).2)⟩

end

end Turaev94.RibbonGraphs
