/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.ThinStrips
import Turaev94.RibbonGraphs.StripReconstruction.AmbientNarrowing
public import Turaev94.RibbonGraphs.StripReconstruction.NarrowedSlicing

/-!
# Narrowed ribbon charts at all regular cuts

Free and attached band bases avoid every internal cutting level. Compactness
therefore allows a single longitudinal margin on which to retain the band
bases while reaching the chosen final width throughout every cut slab.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection

/-- The actual narrowed patch, with the transverse coordinate appropriate to its strand. -/
noncomputable def WidthContraction.strandPatch (W : WidthContraction) (G : RibbonSurface k l)
    (τ : ℝ) : G.Strand → SmoothPatch
  | .inl b => (W.band (G.band b) τ).toSmoothPatch
  | .inr a => (W.annulus (G.annulus a) τ).toSmoothPatch

namespace StandardProjection.SlicedProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Every band base misses the interior cutting levels, including bases on coupons. -/
theorem base_height_ne_cutHeight (d : D.SlicedProjection) (i : d.CutIndex)
    (b : Fin G.surface.bands) (e : Base) {p : Space} (hp : p ∈ (G.surface.band b).base e) :
    p.2.2 ≠ d.cutHeight i := by
  have gap := d.cutHeight_mem_cutGap i
  have interior := d.cutGap_subset_interior i gap
  have mem := hp
  rw [G.surface.base_eq] at mem
  cases h : G.surface.ends (b,e) with
  | input j => rw [h] at mem; exact mem.2.2 ▸ interior.1.ne
  | output j => rw [h] at mem; exact mem.2.2 ▸ interior.2.ne'
  | coupon q side j =>
    have inc := (G.surface.band_coupon b q p).mpr ⟨e,side,j,h,hp⟩
    have inFrame := (D.flat q).1.subset inc.2
    intro eq
    exact d.not_mem_event_interval_of_mem_cutGap i gap (.coupon q) trivial (eq ▸ inFrame.1.2)

private theorem exists_band_end_margin (d : D.SlicedProjection) :
    ∃ m > 0, ∀ (i : d.CutIndex) (b : Fin G.surface.bands) (q : ℝ × ℝ), q ∈ unitSquare →
      |((G.surface.band b).param q).2.2 - d.cutHeight i| ≤ m →
      q.2 ∈ Icc m (1-m) := by
  let height (b : Fin G.surface.bands) (q : ℝ × ℝ) := ((G.surface.band b).param q).2.2
  let dist (j : d.CutIndex × Fin G.surface.bands) (q : ℝ × ℝ) :=
    max (min q.2 (1-q.2)) |height j.2 q - d.cutHeight j.1|
  have cont (j) : Continuous (dist j) :=
    (continuous_snd.min (continuous_const.sub continuous_snd)).max
      (((G.surface.band j.2).smooth.continuous.snd.snd).sub continuous_const).abs
  have pos (j) (q : ℝ × ℝ) (hq : q ∈ unitSquare) : 0 < dist j q := by
    by_contra! le
    have hz := sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right ..).trans le))
    have ends := min_le_iff.mp ((le_max_left ..).trans le)
    rcases ends with low | high
    · have he : q.2 = Base.bottom.coordinate := le_antisymm low hq.2.1
      exact d.base_height_ne_cutHeight j.1 j.2 .bottom (p := (G.surface.band j.2).param q)
        ⟨q.1,hq.1,congrArg (G.surface.band j.2).param (Prod.ext rfl he.symm)⟩ hz
    · have he : q.2 = Base.top.coordinate := le_antisymm hq.2.2 (sub_nonpos.mp high)
      exact d.base_height_ne_cutHeight j.1 j.2 .top (p := (G.surface.band j.2).param q)
        ⟨q.1,hq.1,congrArg (G.surface.band j.2).param (Prod.ext rfl he.symm)⟩ hz
  have compact : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  choose radius hrad lower using fun j ↦
    compact.exists_forall_le' (cont j).continuousOn (pos j)
  obtain ⟨r,hr,all⟩ := (Set.finite_range radius).isCompact.exists_forall_le'
    continuous_id.continuousOn (by rintro _ ⟨j,rfl⟩; exact hrad j)
  refine ⟨r/2,half_pos hr,fun i b q hq near ↦ ?_⟩
  have bound : r ≤ dist (i,b) q := (all _ (mem_range_self (f := radius) (i,b))).trans
    (lower (i,b) q hq)
  have mid := (le_max_iff.mp bound).resolve_right
    (fun h ↦ (half_lt_self hr).not_ge (h.trans near))
  exact ⟨(half_le_self hr.le).trans (le_min_iff.mp mid).1,
    by linarith only [(le_min_iff.mp mid).2, hr]⟩

/-- Every point of the narrowed band or annulus in a cut slab has zero depth
after the simultaneous depth translation. The same narrowing works at every cut. -/
private theorem exists_flat_narrowed_cuts_bounded (d : D.SlicedProjection) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (e : E.SlicedProjection)
      (W : WidthContraction) (η : ℝ), d.realization = e.realization ∧
      d.readWord = e.readWord ∧ 0 < η ∧ W.scale ≤ ε ∧
      (∀ i j q, q ∈ unitSquare → |((G.surface.band j).param q).2.2 - d.cutHeight i| ≤ η →
        q.2 ∈ Icc W.endMargin (1-W.endMargin)) ∧
      ∀ (i : d.CutIndex) (r : G.surface.Strand) (q : ℝ × ℝ), q ∈ unitSquare →
        let p := (W.strandPatch G.surface 1 r).param q
        |p.2.2 - d.cutHeight i| ≤ η → (b.isotopy.endpoint p).2.1 = 0 := by
  obtain ⟨b,E,e,realization,word,δ,hδ,flat⟩ := d.exists_slicedLift_flat_on_subribbons
  obtain ⟨m,hm,margin⟩ := d.exists_band_end_margin
  let W : WidthContraction := ⟨min (min δ ε) 1, lt_min (lt_min hδ hε) zero_lt_one, min_le_right .., m, hm⟩
  have width {u : ℝ} (hu : u ∈ Icc 0 1) :
      |1/2 + W.scale*(u-1/2) - 1/2| ≤ δ := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos W.scale_pos]
    exact (mul_le_of_le_one_right W.scale_pos.le (abs_le.mpr
      ⟨by linarith only [hu.1], by linarith only [hu.2]⟩)).trans ((min_le_left ..).trans (min_le_left ..))
  refine ⟨b,E,e,W,min δ m,realization,word,lt_min hδ hm,(min_le_left ..).trans (min_le_right ..),
    fun i j q hq h ↦ margin i j q hq (h.trans (min_le_right ..)),fun i r q hq near ↦ ?_⟩
  cases r with
  | inl j =>
    let v := W.bandMap 1 q
    have hv : v ∈ unitSquare := W.bandMap_mem 1 hq
    have near' : |((G.surface.band j).param v).2.2 - d.cutHeight i| ≤ min δ m := near
    have endGap := margin i j v hv (near'.trans (min_le_right ..))
    apply flat i (.inl j) v hv _ (near'.trans (min_le_left ..))
    change |(W.bandMap 1 q).1 - 1/2| ≤ δ
    rw [W.bandMap_one_middle (p := q) endGap.1 endGap.2]
    exact width hq.1
  | inr a =>
    let v := W.annulusMap 1 q
    have near' : |((G.surface.annulus a).param v).2.2 - d.cutHeight i| ≤ min δ m := near
    apply flat i (.inr a) v (W.annulusMap_mem 1 hq) _ (near'.trans (min_le_left ..))
    change |(W.annulusMap 1 q).2 - 1/2| ≤ δ
    rw [W.annulusMap_one]
    exact width hq.2

/-- Every point of the narrowed band or annulus in a cut slab has zero depth
after the simultaneous depth translation. The same narrowing works at every cut. -/
theorem exists_flat_narrowed_cuts (d : D.SlicedProjection) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (e : E.SlicedProjection)
      (W : WidthContraction) (η : ℝ), d.realization = e.realization ∧
      d.readWord = e.readWord ∧ 0 < η ∧
      ∀ (i : d.CutIndex) (r : G.surface.Strand) (q : ℝ × ℝ), q ∈ unitSquare →
        let p := (W.strandPatch G.surface 1 r).param q
        |p.2.2 - d.cutHeight i| ≤ η → (b.isotopy.endpoint p).2.1 = 0 := by
  obtain ⟨b,E,e,W,η,hr,hw,hη,_,_,flat⟩ := d.exists_flat_narrowed_cuts_bounded 1 zero_lt_one
  exact ⟨b,E,e,W,η,hr,hw,hη,flat⟩

/-- Narrow to a prescribed width bound. All cut slabs miss the coupons and the
tapered band ends, and the full narrowed surface there has zero depth. -/
theorem exists_sliced_narrowed_cuts_bounded (d : D.SlicedProjection) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (W : WidthContraction)
      (n : (W.projection 1 (b.lift G) E).SlicedProjection) (η : ℝ),
      n.readWord = d.readWord ∧ 0 < η ∧ W.scale ≤ ε ∧
        (∀ i j q, q ∈ unitSquare → |((G.surface.band j).param q).2.2 - d.cutHeight i| ≤ η →
          q.2 ∈ Icc W.endMargin (1-W.endMargin)) ∧
        (∀ i j p, p ∈ (G.surface.coupon j).support → η < |p.2.2 - d.cutHeight i|) ∧
        ∀ (i : d.CutIndex) (p : Space), p ∈ (W.graph 1 (b.lift G)).surface.support →
          |p.2.2 - d.cutHeight i| ≤ η → p.2.1 = 0 := by
  obtain ⟨b,E,e,W,η,_,word,pos,scale,margin,flat⟩ := d.exists_flat_narrowed_cuts_bounded ε hε
  obtain ⟨n,_,hw⟩ := W.exists_slicing 1 (b.lift G) E e
  let frames := ⋃ q, (D.frame q).rectangle
  have compact : IsCompact frames := isCompact_iUnion fun q ↦ isCompact_Icc.prod isCompact_Icc
  have gaps (i : d.CutIndex) : ∃ a > 0, ∀ x ∈ frames, a ≤ |x.2 - d.cutHeight i| := by
    apply compact.exists_forall_le' ((continuous_snd.sub continuous_const).abs.continuousOn)
    intro x hx
    apply abs_pos.mpr
    intro eq
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    have he : x.2 = d.cutHeight i := sub_eq_zero.mp eq
    exact d.not_mem_event_interval_of_mem_cutGap i (d.cutHeight_mem_cutGap i) (.coupon q) trivial
      (show d.cutHeight i ∈ Icc (D.frame q).bottom (D.frame q).top from he ▸ hq.2)
  choose a ha bound using gaps
  obtain ⟨r,hr,small⟩ := (Set.finite_range a).isCompact.exists_forall_le' continuous_id.continuousOn
    (by rintro _ ⟨i,rfl⟩; exact ha i)
  have couponGap (i) (j) (p) (hp : p ∈ (G.surface.coupon j).support) :
      min η (r/2) < |p.2.2 - d.cutHeight i| := by
    have pic : picture p ∈ frames := mem_iUnion.mpr ⟨j,((D.flat j).1.subset hp).1⟩
    exact (min_le_right ..).trans_lt ((half_lt_self hr).trans_le
      ((small _ (mem_range_self (f := a) i)).trans (bound i (picture p) pic)))
  refine ⟨b,E,W,n,min η (r/2),hw.trans word.symm,lt_min pos (half_pos hr),scale,
    fun i j q hq h ↦ margin i j q hq (h.trans (min_le_left ..)),couponGap,fun i p mem near ↦ ?_⟩
  rcases mem with (hb | hann) | hc
  · obtain ⟨j,q,hq,rfl⟩ := mem_iUnion.mp hb
    exact flat i (.inl j) q hq (near.trans (min_le_left ..))
  · obtain ⟨j,q,hq,rfl⟩ := mem_iUnion.mp hann
    exact flat i (.inr j) q hq (near.trans (min_le_left ..))
  · obtain ⟨j,q,hq,rfl⟩ := mem_iUnion.mp hc
    exact False.elim ((couponGap i j _ (mem_image_of_mem (G.surface.coupon j).param hq)).not_ge near)

/-- A complete slicing with the original literal word on an actual colored ribbon
surface that is planar throughout the full width of all the selected cut slabs. -/
theorem exists_sliced_narrowed_cuts (d : D.SlicedProjection) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (W : WidthContraction)
      (n : (W.projection 1 (b.lift G) E).SlicedProjection) (η : ℝ),
      n.readWord = d.readWord ∧ 0 < η ∧
        ∀ (i : d.CutIndex) (p : Space), p ∈ (W.graph 1 (b.lift G)).surface.support →
          |p.2.2 - d.cutHeight i| ≤ η → p.2.1 = 0 := by
  obtain ⟨b,E,W,n,η,hw,hη,_,_,_,flat⟩ := d.exists_sliced_narrowed_cuts_bounded 1 zero_lt_one
  exact ⟨b,E,W,n,η,hw,hη,flat⟩

/-- Simultaneous narrowing and depth translation preserve the relative isotopy
class and the read word. Every point of the resulting surface in an internal
cut slab lies in the picture plane. -/
theorem exists_isotopic_sliced_narrowed_cuts (d : D.SlicedProjection) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (W : WidthContraction)
      (n : (W.projection 1 (b.lift G) E).SlicedProjection) (η : ℝ),
      AmbientIsotopic G (W.graph 1 (b.lift G)) ∧ n.readWord = d.readWord ∧ 0 < η ∧
        ∀ (i : d.CutIndex) (p : Space), p ∈ (W.graph 1 (b.lift G)).surface.support →
          |p.2.2 - d.cutHeight i| ≤ η → p.2.1 = 0 := by
  obtain ⟨b,E,W,n,η,word,pos,flat⟩ := d.exists_sliced_narrowed_cuts
  exact ⟨b,E,W,n,η,ambientIsotopic_equivalence.trans
    (b.isotopy.ambientIsotopic_mapColoredSurface G b.collared) (W.ambientIsotopic_graph 1 (b.lift G)),word,pos,flat⟩

end StandardProjection.SlicedProjection

end Turaev94.RibbonGraphs
