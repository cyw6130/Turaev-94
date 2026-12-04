/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CouponDepth
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cutoffs for clearing coupon rectangles

Each positive-area rectangle contains an open disk missed by all projected
cores. In its column we can contract picture coordinates towards this disk at
depths separated from the coupon. The cutoff is supported away from every
coupon and vanishes throughout the height intervals of the other frames.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

/-- A point of the rectangle has a neighborhood missed even by the seams
of the annular cores. -/
theorem RibbonSurface.exists_nhds_disjoint_projectedCores (F : CouponFrame) :
    ∃ c ∈ F.rectangle, ∀ᶠ u in 𝓝 c, ∀ p : G.CorePoint, G.location p ≠ u := by
  let S r := G.projectedCore r '' Icc (0 : ℝ) 1
  have smooth (r) : ContDiff ℝ ∞ (G.projectedCore r) :=
    (contDiff_fst.prodMk contDiff_snd.snd : ContDiff ℝ ∞ picture).comp (G.contDiff_coreCurve r)
  have closed (r) : IsClosed (S r) := (isCompact_Icc.image (smooth r).continuous).isClosed
  have dense (r) : Dense (S r)ᶜ :=
    ((smooth r).differentiable (by decide) |>.dense_compl_range_of_finrank_lt_finrank
      (by norm_num [Module.finrank_prod])).mono (compl_subset_compl.mpr (image_subset_range ..))
  let V := ⋂ r, (S r)ᶜ
  have d : Dense V := dense_iInter_of_isOpen (fun r ↦ (closed r).isOpen_compl) dense
  obtain ⟨c,hc,hV⟩ := d.inter_open_nonempty (Ioo F.left F.right ×ˢ Ioo F.bottom F.top)
    (isOpen_Ioo.prod isOpen_Ioo) ((nonempty_Ioo.mpr F.width_pos).prod (nonempty_Ioo.mpr F.height_pos))
  refine ⟨c, ⟨Ioo_subset_Icc_self hc.1,Ioo_subset_Icc_self hc.2⟩, ?_⟩
  filter_upwards [(isOpen_iInter_of_finite fun r ↦ (closed r).isOpen_compl).mem_nhds hV] with u hu p eq
  exact mem_iInter.mp hu p.1 ⟨p.2.val, G.coreParam_mem_Icc p, eq⟩

namespace CouponFrame

variable {G} {F : Fin G.coupons → CouponFrame}

/-- A compactly supported smooth coefficient, bounded between zero and one.
Over its rectangle it equals one at all surface depths outside the safe
neighborhood of the coupon. Its closed support avoids every marked coupon. -/
theorem exists_contact_cutoff (flat : ∀ i, (F i).Realizes (G.coupon i))
    (sep : Pairwise fun i j ↦ Disjoint (Icc (F i).bottom (F i).top) (Icc (F j).bottom (F j).top))
    (q : Fin G.coupons) :
    ∃ (O : Set ℝ) (b : Space → ℝ), O ∈ 𝓝 (F q).depth ∧
      (∀ y ∈ O, ∀ u ∈ (F q).rectangle, (u.1,y,u.2) ∈ G.support → y = (F q).depth) ∧
      ContDiff ℝ ∞ b ∧ (∀ x, b x ∈ Icc 0 1) ∧ HasCompactSupport b ∧
      (∀ x ∈ tsupport b, x.2.2 ∈ Ioo (0 : ℝ) 1 ∧ x.2.1 ≠ (F q).depth ∧
        ∀ i, i ≠ q → x.2.2 ∉ Icc (F i).bottom (F i).top) ∧
      ∀ x : Space, picture x ∈ (F q).rectangle → x.2.1 ∈ (fun v : Space ↦ v.2.1) '' G.support →
        x.2.1 ∉ O → b x = 1 := by
  obtain ⟨O,hOsub,hO,hdepth⟩ := mem_nhds_iff.mp (eventually_eq_depth_on_rectangle (G := G) (flat q))
  let depths := (fun v : Space ↦ v.2.1) '' G.support
  let lift (p : (ℝ × ℝ) × ℝ) : Space := (p.1.1,p.2,p.1.2)
  let K := lift '' ((F q).rectangle ×ˢ (depths ∩ Oᶜ))
  have compact : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod
    ((G.isCompact.image continuous_snd.fst).inter_right hO.isClosed_compl)).image
    (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))
  let U := {x : Space | x.2.2 ∈ Ioo (0 : ℝ) 1} ∩
    {x : Space | x.2.1 ≠ (F q).depth} ∩
    ⋂ i : {i // i ≠ q}, {x : Space | x.2.2 ∉ Icc (F i).bottom (F i).top}
  have op : IsOpen U := ((isOpen_Ioo.preimage continuous_snd.snd).inter
    (isOpen_ne_fun continuous_snd.fst continuous_const)).inter (isOpen_iInter_of_finite fun _ ↦
      isClosed_Icc.isOpen_compl.preimage continuous_snd.snd)
  have sub : K ⊆ U := by
    rintro _ ⟨⟨u,y⟩,⟨hu,_,hy⟩,rfl⟩
    have onQ : (u.1,(F q).depth,u.2) ∈ (G.coupon q).support := (flat q).1 ▸ ⟨hu,rfl⟩
    exact ⟨⟨G.coupon_interior q (p := (u.1,(F q).depth,u.2)) onQ, fun (eq : y = _) ↦ hy (eq.symm ▸ hdepth)⟩,
      mem_iInter.mpr fun i ↦ disjoint_left.mp (sep i.property.symm) hu.2⟩
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between compact op sub
  obtain ⟨b,smooth,rangeB,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior compact.isClosed hKL
  have sb : tsupport b ⊆ L := by
    rw [tsupport,supp]
    exact hL.isClosed.closure_subset_iff.mpr interior_subset
  refine ⟨O,b,hO.mem_nhds hdepth,fun y hy ↦ hOsub hy,smooth,fun x ↦ rangeB ⟨x,rfl⟩,
    hL.of_isClosed_subset (isClosed_tsupport _) sb,?_,?_⟩
  · intro x hx
    have h := hLU (sb hx)
    exact ⟨h.1.1,h.1.2,fun i hi ↦ mem_iInter.mp h.2 ⟨i,hi⟩⟩
  · intro x hp hy ho
    exact (one x).mp ⟨(picture x,x.2.1),⟨hp,hy,ho⟩,rfl⟩

end CouponFrame

end Turaev94.RibbonGraphs
