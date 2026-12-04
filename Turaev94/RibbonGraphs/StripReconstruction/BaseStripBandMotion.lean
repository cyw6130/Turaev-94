/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.BaseStripNarrowing
public import Turaev94.RibbonGraphs.StripReconstruction.BaseStripExtension
public import Turaev94.RibbonGraphs.StandardPosition.PositiveCoreFraming

/-!
# Extending a motion given along the cores and the band bases

Narrow both endpoint surfaces by the same material map. On the intermediate
charts, only their middle lines and bases need to be embedded and disjoint.
A neighborhood of those lines and bases suffices to avoid the fixed coupons
on the active part of the motion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function Filter LateralPlacement
open scoped ContDiff Topology

private theorem exists_band_contraction (G : RibbonSurface k l) (W : WidthContraction) :
    ∃ I : AmbientIsotopy, (∀ j, EqOn I.endpoint id (G.coupon j).support) ∧
      ∀ b, EqOn (I.endpoint ∘ (G.band b).param) ((G.band b).param ∘ W.bandMap 1) unitSquare := by
  let r (v : ℝ) := W.factor 1 (profile W.endMargin v)
  have sm : ContDiff ℝ ∞ r := by unfold r WidthContraction.factor profile; fun_prop
  have ends (e : Base) : r =ᶠ[𝓝 e.coordinate] fun _ ↦ 1 := by
    cases e with
    | bottom =>
      filter_upwards [gt_mem_nhds (half_pos W.endMargin_pos)] with t ht
      simp only [r,profile_lower W.endMargin_pos ht.le,WidthContraction.factor,mul_zero,zero_mul,sub_zero]
    | top =>
      filter_upwards [lt_mem_nhds (sub_lt_self 1 (half_pos W.endMargin_pos))] with t ht
      simp only [r,profile_upper W.endMargin_pos ht.le,WidthContraction.factor,mul_zero,zero_mul,sub_zero]
  obtain ⟨I,_,fix,hit,_⟩ := G.exists_ambient_width_contraction (fun _ ↦ r) (fun _ ↦ 1)
    (fun _ ↦ sm) (fun _ t ↦ W.factor_mem 1 (W.profile_mem t)) (fun _ ↦ ⟨zero_lt_one,le_rfl⟩)
    (fun _ ↦ ends)
  exact ⟨I,fun j x hx ↦ (fix j x hx).self_of_nhds,hit⟩

/-- Match the full band charts of two surfaces by extending a collared motion.
Its spatial differentials need full rank only on the cores and bases. Along the
part of each core that can move, the path must avoid the common coupon support. -/
theorem exists_isotopy_of_band_core_motion {k l : ℕ} (G H : RibbonSurface k l)
    (e : Fin G.bands ≃ Fin H.bands)
    (coupons : (⋃ j, (G.coupon j).support) = ⋃ j, (H.coupon j).support)
    (P : Fin G.bands → ℝ → (ℝ × ℝ) → Space) (smooth : ∀ i, ContDiff ℝ ∞ (uncurry (P i)))
    (start : ∀ i, EqOn (P i 0) (G.band i).param unitSquare)
    (finish : ∀ i, EqOn (P i 1) (H.band (e i)).param unitSquare)
    (inside : ∀ i a, a ∈ Icc (0:ℝ) 1 → MapsTo (P i a) unitSquare slab)
    (imm : ∀ i a, a ∈ Icc (0:ℝ) 1 → ∀ p ∈ bandCoreAndBases, Injective (fderiv ℝ (P i a) p))
    (emb : ∀ i a, a ∈ Icc (0:ℝ) 1 → InjOn (P i a) bandCoreAndBases)
    (disj : ∀ a ∈ Icc (0:ℝ) 1, Pairwise fun i j ↦
      Disjoint (P i a '' bandCoreAndBases) (P j a '' bandCoreAndBases))
    {δ : ℝ} (pos : 0 < δ)
    (ends : ∀ i a, a ∈ Icc (0:ℝ) 1 → ∀ p ∈ unitSquare, p.2 ∉ Icc δ (1-δ) → P i a p = P i 0 p)
    (free : ∀ i a, a ∈ Icc (0:ℝ) 1 → ∀ t ∈ Icc (0:ℝ) 1, t ∈ Icc δ (1-δ) →
      (P i a (1/2,t)).2.2 ∈ Ioo (0:ℝ) 1 ∧ ∀ j, P i a (1/2,t) ∉ (G.coupon j).support) :
    ∃ I : AmbientIsotopy, (∀ j, EqOn I.endpoint id (G.coupon j).support) ∧
      ∀ i, EqOn (I.endpoint ∘ (G.band i).param) (H.band (e i)).param unitSquare := by
  let O := ⋃ j, (G.coupon j).support
  have closed : IsClosed O := isClosed_iUnion_of_finite fun j ↦ (G.coupon j).isCompact_support.isClosed
  let Z := (fun x : Space ↦ x.2.2) ⁻¹' Ioo (0:ℝ) 1 ∩ Oᶜ
  let V (i : Fin G.bands) := (fun q : ℝ × ℝ × ℝ ↦ q.2.2) ⁻¹' (Icc δ (1-δ))ᶜ ∪ uncurry (P i) ⁻¹' Z
  have op (i) : IsOpen (V i) := (isClosed_Icc.isOpen_compl.preimage continuous_snd.snd).union
    (((isOpen_Ioo.preimage continuous_snd.snd).inter closed.isOpen_compl).preimage (smooth i).continuous)
  have cover : Icc (0:ℝ) 1 ×ˢ bandCoreAndBases ⊆ ⋂ i, V i := by
    rintro ⟨a,w,t⟩ ⟨ha,spine⟩
    apply mem_iInter.mpr
    intro i
    by_cases ht : t ∈ Icc δ (1-δ)
    · right
      rcases spine with ⟨hw,hv⟩ | ⟨_,side⟩
      · obtain rfl : w = 1/2 := hw
        have h := free i a ha t hv ht
        exact ⟨h.1,fun mem ↦ (mem_iUnion.mp mem).elim fun j hj ↦ h.2 j hj⟩
      · rcases side with h | h
        · obtain rfl : t = 0 := h
          exact (pos.not_ge ht.1).elim
        · obtain rfl : t = 1 := h
          exact ((sub_lt_self 1 pos).not_ge ht.2).elim
    · exact .inl ht
  obtain ⟨W,ok⟩ := exists_embedded_narrow_band_motion P smooth imm emb disj (isOpen_iInter_of_finite op) cover
  let Q (i : Fin G.bands) (a : ℝ) := P i a ∘ W.bandMap 1
  have sq (i) : ContDiff ℝ ∞ (uncurry (Q i)) := (smooth i).comp
    (contDiff_fst.prodMk (W.smooth_bandMap.comp (contDiff_const.prodMk contDiff_snd)))
  let K := unitSquare ∩ Prod.snd ⁻¹' Icc δ (1-δ)
  have cK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_Icc.preimage continuous_snd)
  have oslab : O ⊆ slab := fun x hx ↦ G.in_slab x (.inr hx)
  obtain ⟨I,fix,move⟩ := exists_isotopy_of_rectangle_motion Q sq
    (fun i a ha ↦ (ok a ha).2.1 i) (fun i a ha ↦ (ok a ha).2.2.1 i) (fun a ha ↦ (ok a ha).2.2.2)
    (fun i a ha p hp ↦ inside i a ha (W.bandMap_mem 1 hp)) O closed oslab
    (fun _ ↦ K) (fun _ ↦ cK) (fun _ ↦ inter_subset_left)
    (fun i a ha p hp ↦ (mem_iInter.mp ((ok a ha).1 p hp.1) i).resolve_left (fun hn ↦ hn hp.2))
    (fun i a ha p hp hn ↦ ends i a ha _ (W.bandMap_mem 1 hp) (fun ht ↦ hn ⟨hp,ht⟩))
  obtain ⟨A,fixA,shrinkA⟩ := exists_band_contraction G W
  obtain ⟨B,fixB,shrinkB⟩ := exists_band_contraction H W
  refine ⟨(A.trans I).trans B.symm,fun j x hx ↦ ?_,fun i p hp ↦ ?_⟩
  · have mem : x ∈ O := mem_iUnion.mpr ⟨j,hx⟩
    obtain ⟨q,hq⟩ := mem_iUnion.mp (coupons ▸ mem : x ∈ ⋃ j, (H.coupon j).support)
    change B.backward (1,I.endpoint (A.endpoint x)) = x
    rw [show A.endpoint x = x from fixA j hx,show I.endpoint x = x from fix mem]
    conv_lhs => rw [← show B.endpoint x = x from fixB q hq]
    exact B.left_inv 1 ⟨zero_le_one,le_rfl⟩ x (oslab mem)
  · have w := W.bandMap_mem 1 hp
    change B.backward (1,I.endpoint (A.endpoint ((G.band i).param p))) = _
    rw [show A.endpoint ((G.band i).param p) = _ from shrinkA i hp]
    change B.backward (1,I.endpoint ((G.band i).param (W.bandMap 1 p))) = _
    rw [← start i w,show I.endpoint (P i 0 (W.bandMap 1 p)) = _ from move i hp]
    change B.backward (1,P i 1 (W.bandMap 1 p)) = _
    rw [finish i w,← show B.endpoint ((H.band (e i)).param p) = (H.band (e i)).param (W.bandMap 1 p)
      from shrinkB (e i) hp]
    exact B.left_inv 1 ⟨zero_le_one,le_rfl⟩ _ (H.in_slab _ (.inl (.inl (mem_iUnion.mpr ⟨e i,p,hp,rfl⟩))))

end Turaev94.RibbonGraphs
