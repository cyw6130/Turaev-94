/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainOrientation
public import Turaev94.RibbonGraphs.CategoryProofs.CollarOrientation
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Transverse fields adapted to the joining plane

Interpolate with the negative-depth normal in a thin boundary collar.
The collar avoids the annuli and coupons, and the entire positive cone of
every incident band there consists of vectors of negative depth.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

/-- A transverse field on all pieces, with the prescribed boundary convention. -/
structure RibbonSurface.Orients (G : RibbonSurface k l) (v : Space → Space) : Prop where
  continuous : ContinuousOn v G.support
  bands : ∀ b, (G.band b).positivelyOriented v
  annuli : ∀ a, (G.annulus a).positivelyOriented v
  coupons : ∀ q, (G.coupon q).positivelyOriented v
  boundary : ∀ x ∈ G.support, x.2.2 = 0 ∨ x.2.2 = 1 → (v x).2.1 < 0

theorem RibbonSurface.exists_field_at_plane (G : RibbonSurface k l) (e : Base) :
    ∃ v : Space → Space, G.Orients v ∧ ∀ x : Space, x.2.2 = e.coordinate → v x = (0,-1,0) := by
  obtain ⟨v,hv,bv,av,qv,edge⟩ := G.orientation
  obtain ⟨a,ha,cone⟩ := G.exists_band_orientation_collar e
  let other := (⋃ j, (G.annulus j).support) ∪ ⋃ j, (G.coupon j).support
  have compact : IsCompact other := (isCompact_iUnion fun j ↦ (G.annulus j).isCompact_support).union
    (isCompact_iUnion fun j ↦ (G.coupon j).isCompact_support)
  let z (x : Space) := |x.2.2-e.coordinate|
  have hz : Continuous z := (continuous_snd.snd.sub continuous_const).abs
  have pos (x : Space) (hx : x ∈ other) : 0 < z x := by
    have hi : x.2.2 ∈ Ioo 0 1 := by
      obtain hx|hx := hx <;> obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      · exact G.annulus_interior j hj
      · exact G.coupon_interior j hj
    apply abs_pos.mpr ∘ sub_ne_zero.mpr
    cases e
    · exact hi.1.ne'
    · exact hi.2.ne
  obtain ⟨b,hb,far⟩ := compact.exists_forall_le' hz.continuousOn pos
  let d := min a b
  have hd : 0 < d := lt_min ha hb
  let w (x : Space) := min 1 (z x / d)
  have hw : Continuous w := continuous_const.min (hz.div_const d)
  let field (x : Space) := w x • v x + (1-w x) • ((0,-1,0) : Space)
  have far_eq {x : Space} (h : d ≤ z x) : field x = v x := by
    have hw' : w x = 1 := min_eq_left ((one_le_div hd).mpr h)
    simp [field,hw']
  have near_eq (x : Space) (hx : x.2.2 = e.coordinate) : field x = (0,-1,0) := by
    simp [field,w,z,hx]
  refine ⟨field,⟨(hw.continuousOn.smul hv).add ((continuous_const.sub hw).continuousOn.smul continuousOn_const),
    ?_,?_,?_,?_⟩,near_eq⟩
  · intro i p hp
    let B := G.band i
    let x := B.param p
    change B.PositiveAt p (field x)
    by_cases hf : d ≤ z x
    · rw [far_eq hf]; exact bv i p hp
    have close := lt_of_not_ge hf
    have atx := cone i x (v x) (close.trans_le (min_le_left ..))
    have old := (B.toRectangle.mem_orientedSupport_iff hp (v x)).mpr (bv i p hp)
    have neg := (atx.mp old).2
    apply (B.toRectangle.mem_orientedSupport_iff hp _).mp
    apply (cone i x _ (close.trans_le (min_le_left ..))).mpr
    refine ⟨mem_image_of_mem _ hp,?_⟩
    have h₀ : 0 ≤ w x := le_min zero_le_one (div_nonneg (abs_nonneg _) hd.le)
    have h₁ : w x ≤ 1 := min_le_left ..
    change w x * (v x).2.1 + (1-w x) * (-1) < 0
    rcases eq_or_lt_of_le h₀ with h|h
    · rw [← h]; norm_num
    · linarith [mul_neg_of_pos_of_neg h neg]
  · intro j p hp
    change (G.annulus j).PositiveAt p (field _)
    rw [far_eq (le_trans (min_le_right ..) (far _ (Or.inl (mem_iUnion.mpr ⟨j,mem_image_of_mem _ hp⟩))))]
    exact av j p hp
  · intro j p hp
    change (G.coupon j).PositiveAt p (field _)
    rw [far_eq (le_trans (min_le_right ..) (far _ (Or.inr (mem_iUnion.mpr ⟨j,mem_image_of_mem _ hp⟩))))]
    exact qv j p hp
  · intro x hx hx'
    have neg : (v x).2.1 < 0 := by simpa [orientedVolume] using edge x hx hx'
    have h₀ : 0 ≤ w x := le_min zero_le_one (div_nonneg (abs_nonneg _) hd.le)
    have h₁ : w x ≤ 1 := min_le_left ..
    change w x * (v x).2.1 + (1-w x) * (-1) < 0
    rcases eq_or_lt_of_le h₀ with h|h
    · rw [← h]; norm_num
    · linarith [mul_neg_of_pos_of_neg h neg]

end Turaev94.RibbonGraphs
