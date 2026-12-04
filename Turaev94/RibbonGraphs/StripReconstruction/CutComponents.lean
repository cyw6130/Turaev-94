/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutHeights
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Components at a regular horizontal cut

Each coupon belongs wholly to one half. Consecutive visits of an annular
core to the cut are less than a turn apart and bound an arc strictly in one
open half-slab. The statement uses arbitrary real lifts of the angular
parameter, including lifts on either side of the chart seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.SlicedProjection

open Set Function CategoryTheory Filter

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
  (d : D.SlicedProjection) (i : d.CutIndex)

/-- The complete coupon patch belongs strictly to one side of any internal cut. -/
theorem coupon_below_or_above_cut (q : Fin G.surface.coupons) :
    (∀ p ∈ (G.surface.coupon q).support, p.2.2 < d.cutHeight i) ∨
    (∀ p ∈ (G.surface.coupon q).support, d.cutHeight i < p.2.2) := by
  have gap := d.not_mem_event_interval_of_mem_cutGap i (d.cutHeight_mem_cutGap i) (.coupon q) trivial
  change d.cutHeight i ∉ Icc (D.frame q).bottom (D.frame q).top at gap
  rcases lt_or_ge (D.frame q).top (d.cutHeight i) with low | ge
  · exact .inl fun p hp ↦ (((D.flat q).1.subset hp).1.2.2).trans_lt low
  · have high := lt_of_not_ge (fun le ↦ gap ⟨le,ge⟩)
    exact .inr fun p hp ↦ high.trans_le (((D.flat q).1.subset hp).1.2.1)

/-- A patch disjoint from the cut plane lies entirely in one open half-slab. -/
theorem _root_.Turaev94.RibbonGraphs.SmoothPatch.below_or_above_of_avoids_plane
    (P : SmoothPatch) {z : ℝ} (avoids : ∀ p ∈ P.support, p.2.2 ≠ z) :
    (∀ p ∈ P.support, p.2.2 < z) ∨ (∀ p ∈ P.support, z < p.2.2) := by
  have conn : _root_.IsPreconnected P.support := (isPreconnected_Icc.prod isPreconnected_Icc).image
    _ P.smooth.continuous.continuousOn
  exact (conn.mapsTo_Ioi_or_Iio continuous_snd.snd.continuousOn avoids).symm

/-- Starting at any visit to a cut by a closed core, the next visit in the
positive angular direction exists strictly before the end of the turn. The
open arc between them lies wholly above or wholly below the cut. -/
theorem exists_next_annular_cut (a : Fin G.surface.annuli) (u : ℝ)
    (atCut : G.surface.heightFunction (.inr a) u = d.cutHeight i) :
    ∃ v ∈ Ioo u (u+1), G.surface.heightFunction (.inr a) v = d.cutHeight i ∧
      ((∀ w ∈ Ioo u v, G.surface.heightFunction (.inr a) w < d.cutHeight i) ∨
       (∀ w ∈ Ioo u v, d.cutHeight i < G.surface.heightFunction (.inr a) w)) := by
  let f := G.surface.heightFunction (.inr a)
  let c := d.cutHeight i
  let pt (w : ℝ) := G.surface.corePointAt (.inr a) w trivial
  have norm (w : ℝ) : f (pt w).2.val = f w :=
    congrArg Prod.snd (G.surface.location_corePointAt (.inr a) w trivial)
  have per : Periodic f 1 := fun w ↦ congrArg (fun p : Space ↦ p.2.2)
    ((G.surface.annulus a).periodic (1/2) (by norm_num) w)
  have cf : Continuous f := (G.surface.contDiff_projectedCore _).continuous.snd
  let K := {v ∈ Ioo u (u+1) | f v = c}
  have nonempty : K.Nonempty := by
    by_contra hn
    have avoids : ∀ v ∈ Ioo u (u+1), f v ≠ c := fun v hv eq ↦ hn ⟨v,hv,eq⟩
    have wrap (w : ℝ) : ∃ v ∈ Ioo u (u+1), f v = f w ∨ f w = c := by
      let t := toIcoMod zero_lt_one u w
      have ht := toIcoMod_mem_Ico zero_lt_one u w
      have same : f t = f w := per.sub_zsmul_eq _
      rcases ht.1.eq_or_lt with eq | lt
      · exact ⟨u+1/2,by constructor <;> linarith,.inr (same.symm.trans ((congrArg f eq.symm).trans atCut))⟩
      · exact ⟨t,⟨lt,ht.2⟩,.inl same⟩
    have hc : f (pt u).2.val = c := (norm u).trans atCut
    have gap := d.not_mem_event_interval_of_mem_cutGap i (d.cutHeight_mem_cutGap i)
    rcases isPreconnected_Ioo.mapsTo_Ioi_or_Iio cf.continuousOn avoids with above | below
    · have minOccurs : (Event.minimum (pt u)).Occurs := ⟨trivial,Eventually.of_forall fun w ↦ by
        obtain ⟨v,hv,eq | eq⟩ := wrap w
        · exact hc.le.trans ((above hv).le.trans_eq eq)
        · exact (hc.trans eq.symm).le⟩
      exact gap _ minOccurs ⟨hc.le,hc.ge⟩
    · have maxOccurs : (Event.maximum (pt u)).Occurs := ⟨trivial,Eventually.of_forall fun w ↦ by
        obtain ⟨v,hv,eq | eq⟩ := wrap w
        · exact eq.symm.le.trans ((below hv).le.trans_eq hc.symm)
        · exact (eq.trans hc.symm).le⟩
      exact gap _ maxOccurs ⟨hc.le,hc.ge⟩
  have finite : K.Finite := by
    apply Set.Finite.of_injOn (s := K) (f := pt) (t := {p : G.surface.CorePoint | (G.surface.location p).2 = c})
      (fun v hv ↦ (norm v).trans hv.2) _ (d.generic.finite_level c)
    intro v hv w hw eq
    have same : toIcoMod zero_lt_one 0 v = toIcoMod zero_lt_one 0 w :=
      congrArg (fun p : G.surface.CorePoint ↦ p.2.val) eq
    have hmod := (toIcoMod_eq_toIcoMod zero_lt_one).mp same
    have h' : toIcoMod zero_lt_one u v = toIcoMod zero_lt_one u w :=
      (toIcoMod_eq_toIcoMod zero_lt_one).mpr hmod
    rwa [(toIcoMod_eq_self _).mpr ⟨hv.1.1.le,hv.1.2⟩,(toIcoMod_eq_self _).mpr ⟨hw.1.1.le,hw.1.2⟩] at h'
  obtain ⟨v,hv,first⟩ := Set.exists_min_image K id finite nonempty
  have avoids : ∀ w ∈ Ioo u v, f w ≠ c := fun w hw eq ↦
    hw.2.not_ge (first w ⟨⟨hw.1,hw.2.trans hv.1.2⟩,eq⟩)
  exact ⟨v,hv.1,hv.2,(isPreconnected_Ioo.mapsTo_Ioi_or_Iio cf.continuousOn avoids).symm⟩

end Turaev94.RibbonGraphs.StandardProjection.SlicedProjection
