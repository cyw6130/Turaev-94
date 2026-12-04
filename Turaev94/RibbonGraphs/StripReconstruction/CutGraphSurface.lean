/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutCharts
import Turaev94.RibbonGraphs.StripReconstruction.AmbientNarrowing
import Turaev94.RibbonGraphs.StripReconstruction.CutGraphOrder

/-!
# The full narrowed surface in regular cut slabs

One relative isotopy simultaneously makes all the selected sections planar.
Each section is the union of smooth graphs in transverse width and height,
indexed by the original core fiber at the cut.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection
open scoped Topology
open scoped ContDiff

private theorem mem_support_iff_strip_or_coupon (G : RibbonSurface k l) (x : Space) :
    x ∈ G.support ↔ (∃ (r : G.Strand) (q : ℝ × ℝ), q ∈ unitSquare ∧ G.stripParam r q = x) ∨
      ∃ j, x ∈ (G.coupon j).support := by
  constructor
  · rintro ((h|h)|h)
    · obtain ⟨j,q,hq,rfl⟩ := mem_iUnion.mp h
      exact .inl ⟨.inl j,q,hq,rfl⟩
    · obtain ⟨j,q,hq,rfl⟩ := mem_iUnion.mp h
      exact .inl ⟨.inr j,q.swap,⟨hq.2,hq.1⟩,rfl⟩
    · exact .inr (mem_iUnion.mp h)
  · rintro (⟨j|j,q,hq,rfl⟩|h)
    · exact .inl (.inl (mem_iUnion.mpr ⟨j,q,hq,rfl⟩))
    · exact .inl (.inr (mem_iUnion.mpr ⟨j,q.swap,⟨hq.2,hq.1⟩,rfl⟩))
    · exact .inr (mem_iUnion.mpr h)

namespace StandardProjection.SlicedProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem stripParam_narrowed_at_cut (d : D.SlicedProjection) (i : d.CutIndex)
    (b : DepthTranslation) (W : WidthContraction) (r : G.surface.Strand)
    {η u a : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (margin : ∀ j q, q ∈ unitSquare → |((G.surface.band j).param q).2.2 - d.cutHeight i| ≤ η →
      q.2 ∈ Icc W.endMargin (1-W.endMargin)) :
    let w := 1/2 + W.scale*(u-1/2)
    let x := (W.graph 1 (b.lift G)).surface.stripParam r (u,a)
    let y := G.surface.stripParam r (w,a)
    |x.2.2-d.cutHeight i| ≤ η ∨ |y.2.2-d.cutHeight i| ≤ η → x = b.isotopy.endpoint y := by
  intro w x y near
  cases r with
  | inl j =>
    have mid : a ∈ Icc W.endMargin (1-W.endMargin) :=
      near.elim (margin j (W.bandMap 1 (u,a)) (W.bandMap_mem 1 ⟨hu,ha⟩))
        (margin j (w,a) ⟨WidthContraction.width_mem ⟨W.scale_pos,W.scale_le_one⟩ hu,ha⟩)
    have eq : W.bandMap 1 (u,a) = (w,a) := Prod.ext (W.bandMap_one_middle mid.1 mid.2) rfl
    exact congrArg (fun q ↦ b.isotopy.endpoint ((G.surface.band j).param q)) eq
  | inr j =>
    exact congrArg (fun q ↦ b.isotopy.endpoint ((G.surface.annulus j).param q))
      (Prod.ext rfl (W.annulusMap_one (a,u)))

/-- Every full section of the isotopic narrowed surface near an internal cut
is a union of planar graphs injective in width. Distinct graphs retain the
strict horizontal order of their original core points across the slab. -/
theorem exists_isotopic_sliced_ordered_cut_graphs (d : D.SlicedProjection) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (W : WidthContraction)
      (n : (W.projection 1 (b.lift G) E).SlicedProjection) (η : ℝ)
      (x : (i : d.CutIndex) → d.CutBranch i → ℝ × ℝ → ℝ),
      AmbientIsotopic G (W.graph 1 (b.lift G)) ∧ n.readWord = d.readWord ∧ 0 < η ∧
      ∀ (i : d.CutIndex) (z : ℝ), |z-d.cutHeight i| ≤ η →
        (∀ p u, u ∈ Icc (0:ℝ) 1 → ContDiffAt ℝ ∞ (x i p) (u,z)) ∧
        {q ∈ (W.graph 1 (b.lift G)).surface.support | q.2.2 = z} =
          ⋃ p : d.CutBranch i, (fun u ↦ (x i p (u,z),0,z)) '' Icc (0:ℝ) 1 ∧
        (∀ p, Set.InjOn (fun u ↦ x i p (u,z)) (Icc 0 1)) ∧
        ∀ p r, (G.surface.location p.val).1 < (G.surface.location r.val).1 →
          ∀ u ∈ Icc (0:ℝ) 1, ∀ w ∈ Icc (0:ℝ) 1, x i p (u,z) < x i r (w,z) := by
  obtain ⟨v,δ₀,hδ₀,center,graphs⟩ := d.exists_cut_graphs
  have sv (i) (p : d.CutBranch i) : ContinuousAt (v i p) (1/2,d.cutHeight i) :=
    ((graphs i _ _ (by simpa only [sub_self,abs_zero] using hδ₀.le)
      (by simpa only [sub_self,abs_zero] using hδ₀.le)).1 p).continuousAt
  obtain ⟨δ₁,hδ₁,ordered⟩ := d.exists_ordered_cut_window v center sv
  let δ := min δ₀ δ₁
  have hδ := lt_min hδ₀ hδ₁
  obtain ⟨b,E,W,n,ε,word,hε,scale,margin,noCoupon,flat⟩ := d.exists_sliced_narrowed_cuts_bounded δ hδ
  let K := W.graph 1 (b.lift G)
  let w (u : ℝ) := 1/2 + W.scale*(u-1/2)
  let x (i : d.CutIndex) (p : d.CutBranch i) (q : ℝ × ℝ) :=
    (G.surface.stripParam p.val.1 (w q.1,v i p (w q.1,q.2))).1
  have sw : ContDiff ℝ ∞ w := by unfold w; fun_prop
  have narrow {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : |w u-1/2| ≤ δ := by
    rw [show w u - 1/2 = W.scale*(u-1/2) by dsimp [w]; ring,abs_mul,abs_of_pos W.scale_pos]
    exact (mul_le_of_le_one_right W.scale_pos.le (abs_le.mpr
      ⟨by linarith only [hu.1],by linarith only [hu.2]⟩)).trans scale
  refine ⟨b,E,W,n,min δ ε,x,ambientIsotopic_equivalence.trans
    (b.isotopy.ambientIsotopic_mapColoredSurface G b.collared) (W.ambientIsotopic_graph 1 _),
    word,lt_min hδ hε,fun i z near ↦ ?_⟩
  have hδz := near.trans (min_le_left ..)
  have hεz := near.trans (min_le_right ..)
  have hw₀ {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) := (narrow hu).trans (min_le_left δ₀ δ₁)
  have hz₀ := hδz.trans (min_le_left δ₀ δ₁)
  have close {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
      (w u,z) ∈ Metric.closedBall ((1/2:ℝ),d.cutHeight i) δ₁ := by
    rw [Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact (max_le (narrow hu) hδz).trans (min_le_right ..)
  let point (p : d.CutBranch i) (u : ℝ) := G.surface.stripParam p.val.1 (w u,v i p (w u,z))
  have height (p : d.CutBranch i) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : (point p u).2.2 = z := by
    have mem := mem_range_self (f := fun p : d.CutBranch i ↦ point p u) p
    change point p u ∈ range (fun p : d.CutBranch i ↦ G.surface.stripParam p.val.1 (w u,v i p (w u,z))) at mem
    rw [← (graphs i (w u) z (hw₀ hu) hz₀).2] at mem
    exact mem.elim fun _ h ↦ h.elim fun _ h ↦ h.2.1 ▸ h.2.2
  refine ⟨?_,?_,?_,?_⟩
  · intro p u hu
    have hv := (graphs i (w u) z (hw₀ hu) hz₀).1 p
    exact (G.surface.contDiff_stripParam p.val.1).contDiffAt.comp (u,z)
      ((sw.comp contDiff_fst).contDiffAt.prodMk
        (hv.comp (u,z) (((sw.comp contDiff_fst).prodMk contDiff_snd).contDiffAt))) |>.fst
  · ext q
    constructor
    · rintro ⟨hq,hz⟩
      rcases (mem_support_iff_strip_or_coupon K.surface q).mp hq with ⟨r,⟨u,a⟩,hdom,eq⟩ | ⟨j,hj⟩
      · have newNear : |(K.surface.stripParam r (u,a)).2.2-d.cutHeight i| ≤ ε := eq ▸ hz ▸ hεz
        have move := d.stripParam_narrowed_at_cut i b W r hdom.1 hdom.2 (margin i) (.inl newNear)
        have point := move.symm.trans eq
        have z' : (G.surface.stripParam r (w u,a)).2.2 = z := (congrArg (fun y : Space ↦ y.2.2) point).trans hz
        have cover := (graphs i (w u) z (hw₀ hdom.1) hz₀).2
        have inRange := cover ▸ (show G.surface.stripParam r (w u,a) ∈
          {y : Space | ∃ (s : G.surface.Strand) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧
            G.surface.stripParam s (w u,t) = y ∧ y.2.2 = z} from ⟨r,a,hdom.2,rfl,z'⟩)
        obtain ⟨p,he⟩ := inRange
        have abscissa := congrArg Prod.fst point
        have hx : x i p (u,z) = q.1 := (congrArg Prod.fst he).trans abscissa
        exact mem_iUnion.mpr ⟨p,u,hdom.1,Prod.ext hx (Prod.ext (flat i q hq (hz ▸ hεz)).symm hz.symm)⟩
      · obtain ⟨a,ha,rfl⟩ := hj
        exact ((noCoupon i j _ (mem_image_of_mem (G.surface.coupon j).param ha)).not_ge (hz ▸ hεz)).elim
    · rintro mem
      obtain ⟨p,u,hu,rfl⟩ := mem_iUnion.mp mem
      let y := G.surface.stripParam p.val.1 (w u,v i p (w u,z))
      have cover := (graphs i (w u) z (hw₀ hu) hz₀).2
      have hy : y ∈ range (fun p : d.CutBranch i ↦ G.surface.stripParam p.val.1 (w u,v i p (w u,z))) :=
        mem_range_self p
      rw [← cover] at hy
      obtain ⟨r,a,ha,eq,height⟩ := hy
      have newNear : |(G.surface.stripParam r (w u,a)).2.2-d.cutHeight i| ≤ ε := eq ▸ height ▸ hεz
      have move := d.stripParam_narrowed_at_cut i b W r hu ha (margin i) (.inr newNear)
      have target := move.trans (congrArg b.isotopy.endpoint eq)
      let k := K.surface.stripParam r (u,a)
      have mem : k ∈ K.surface.support := (mem_support_iff_strip_or_coupon K.surface k).mpr
        (.inl ⟨r,(u,a),⟨hu,ha⟩,rfl⟩)
      have kz : k.2.2 = z := (congrArg (fun y : Space ↦ y.2.2) target).trans height
      have abscissa := congrArg Prod.fst target
      have kx : k.1 = x i p (u,z) := abscissa
      have ky := flat i k mem (kz ▸ hεz)
      refine ⟨?_,rfl⟩
      change (x i p (u,z),0,z) ∈ K.surface.support
      rw [← show k = (x i p (u,z),0,z) from Prod.ext kx (Prod.ext ky kz)]
      exact mem
  · intro p u hu a ha eq
    have same : picture (point p u) = picture (point p a) :=
      Prod.ext eq ((height p u hu).trans (height p a ha).symm)
    have widths := (ordered i).1 p _ (close hu) _ (close ha) same
    change 1/2 + W.scale*(u-1/2) = 1/2 + W.scale*(a-1/2) at widths
    exact sub_left_injective (mul_left_cancel₀ W.scale_pos.ne' (add_left_cancel widths))
  · intro p r lt u hu a ha
    exact (ordered i).2 p r lt _ (close hu) _ (close ha)

/-- Every full section of the isotopic narrowed surface near an internal cut
is the union of the displayed planar graphs, with the original cut branches
and the full closed width interval as parameters. -/
theorem exists_isotopic_sliced_cut_graphs (d : D.SlicedProjection) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (W : WidthContraction)
      (n : (W.projection 1 (b.lift G) E).SlicedProjection) (η : ℝ)
      (x : (i : d.CutIndex) → d.CutBranch i → ℝ × ℝ → ℝ),
      AmbientIsotopic G (W.graph 1 (b.lift G)) ∧ n.readWord = d.readWord ∧ 0 < η ∧
      ∀ (i : d.CutIndex) (z : ℝ), |z-d.cutHeight i| ≤ η →
        (∀ p u, u ∈ Icc (0:ℝ) 1 → ContDiffAt ℝ ∞ (x i p) (u,z)) ∧
        {q ∈ (W.graph 1 (b.lift G)).surface.support | q.2.2 = z} =
          ⋃ p : d.CutBranch i, (fun u ↦ (x i p (u,z),0,z)) '' Icc (0:ℝ) 1 := by
  obtain ⟨b,E,W,n,η,x,iso,word,pos,sections⟩ := d.exists_isotopic_sliced_ordered_cut_graphs
  exact ⟨b,E,W,n,η,x,iso,word,pos,fun i z hz ↦ ⟨(sections i z hz).1,(sections i z hz).2.1⟩⟩

end StandardProjection.SlicedProjection

end Turaev94.RibbonGraphs
