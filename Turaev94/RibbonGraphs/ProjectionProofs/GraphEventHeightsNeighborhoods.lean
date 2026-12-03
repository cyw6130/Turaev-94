/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsPoints
public import Turaev94.RibbonGraphs.ProjectionProofs.CouponCutsFibers
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
import Turaev94.RibbonGraphs.ProjectionProofs.CutAssembly
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Disjoint neighborhoods for compressing frames

Compactness separates each frame from all marked points and from every core
point outside the open frame width. The product neighborhood makes it possible
to vary height alone on every affected core germ. Distinct target heights can
be chosen in the interiors of the original frames.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function CategoryTheory

theorem exists_disjoint_open_neighborhoods {X ι : Type*} [MetricSpace X] [Finite ι]
    (K : ι → Set X) (closed : ∀ i, IsClosed (K i)) (ne : ∀ i, (K i).Nonempty)
    (ds : Pairwise fun i j ↦ Disjoint (K i) (K j)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧ Pairwise fun i j ↦ Disjoint (U i) (U j) := by
  let U i := ⋂ j : {j : ι // j ≠ i}, {x | Metric.infDist x (K i) < Metric.infDist x (K j.val)}
  refine ⟨U,fun i ↦ ⟨isOpen_iInter_of_finite fun j ↦ isOpen_lt
    (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _),?_⟩,?_⟩
  · intro x hx
    apply mem_iInter.mpr
    intro j
    change Metric.infDist x (K i) < Metric.infDist x (K j.val)
    rw [Metric.infDist_zero_of_mem hx]
    apply (Metric.infDist_pos_iff_notMem_closure (ne _)).mp
    rw [(closed _).closure_eq]
    exact disjoint_left.mp (ds j.property.symm) hx
  · intro i j hij
    exact disjoint_left.mpr fun x hi hj ↦ lt_asymm
      (show Metric.infDist x (K i) < Metric.infDist x (K j) from mem_iInter.mp hi ⟨j,hij.symm⟩)
      (show Metric.infDist x (K j) < Metric.infDist x (K i) from mem_iInter.mp hj ⟨i,hij⟩)

private theorem exists_distinct_heights {n : ℕ} (F : Fin n → CouponFrame) (B : Set ℝ)
    (finite : B.Finite) : ∃ c : Fin n → ℝ, Injective c ∧
      ∀ i, c i ∈ Ioo (F i).bottom (F i).top ∧ c i ∉ B := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨d,inj,mem⟩ := ih (fun i ↦ F i.succ)
    have many := (Ioo_infinite (F 0).height_pos).sdiff (finite.union (finite_range d))
    obtain ⟨v,hv,hout⟩ := many.nonempty
    refine ⟨Fin.cons v d,?_,?_⟩
    · intro i j
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
      · exact fun _ ↦ rfl
      · exact fun h ↦ (hout (.inr ⟨l,h.symm⟩)).elim
      · exact fun h ↦ (hout (.inr ⟨k,h⟩)).elim
      · exact fun h ↦ congrArg Fin.succ (inj h)
    · exact Fin.cases ⟨hv,fun h ↦ hout (.inl h)⟩ mem

/-- Target neighborhoods within the original coupon intervals, avoiding
all prescribed heights, including heights shared by multiple old events. -/
theorem exists_coupon_target_heights {n : ℕ} (F : Fin n → CouponFrame) {B : Set ℝ} (finite : B.Finite) :
    ∃ (c : Fin n → ℝ) (V : Fin n → Set ℝ),
      (∀ i, c i ∈ Ioo (F i).bottom (F i).top ∧ IsOpen (V i) ∧ c i ∈ V i ∧ Disjoint (V i) B) ∧
      Pairwise fun i j ↦ Disjoint (V i) (V j) := by
  obtain ⟨c,inj,mem⟩ := exists_distinct_heights F B finite
  obtain ⟨U,hU,ds⟩ := exists_disjoint_open_neighborhoods (fun i ↦ {c i})
    (fun _ ↦ isClosed_singleton) (fun _ ↦ singleton_nonempty _) (fun _ _ hn ↦
      disjoint_singleton.mpr (inj.ne hn))
  exact ⟨c,fun i ↦ U i \ B,fun i ↦ ⟨(mem i).1,(hU i).1.sdiff finite.isClosed,
    ⟨(hU i).2 (mem_singleton _),(mem i).2⟩,disjoint_left.mpr fun _ hx ↦ hx.2⟩,
    fun _ _ hn ↦ (ds hn).mono sdiff_subset sdiff_subset⟩

namespace RibbonSurface

theorem isCompact_projected_cores {k l : ℕ} (P : RibbonSurface k l) : IsCompact (range P.location) := by
  have eq : range P.location = ⋃ r, P.projectedCore r '' Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact mem_iUnion.mpr ⟨p.1,p.2.val,P.coreParam_mem_Icc p,rfl⟩
    · intro hx
      obtain ⟨r,u,hu,rfl⟩ := mem_iUnion.mp hx
      let adm := P.admissibleParameter_of_mem_Icc r hu
      exact ⟨P.corePointAt r u adm,P.location_corePointAt ..⟩
  rw [eq]
  exact isCompact_iUnion fun r ↦ isCompact_Icc.image (P.contDiff_projectedCore r).continuous

end RibbonSurface

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- Disjoint product neighborhoods of the frames. Every core inside one has
abscissa strictly between the vertical sides of that frame. -/
theorem exists_coupon_product_neighborhoods (D : StandardProjection G) {B : Set (ℝ × ℝ)}
    (finite : B.Finite) (off : ∀ q, Disjoint (D.frame q).rectangle B) :
    ∃ X Y : Fin G.surface.coupons → Set ℝ,
      (∀ q, let F := D.frame q
        IsOpen (X q) ∧ IsOpen (Y q) ∧ Icc F.left F.right ⊆ X q ∧
          Icc F.bottom F.top ⊆ Y q ∧ Y q ⊆ Ioo 0 1 ∧ Disjoint (X q ×ˢ Y q) B ∧
          ∀ p : G.surface.CorePoint, G.surface.location p ∈ X q ×ˢ Y q →
            (G.surface.location p).1 ∈ Ioo F.left F.right) ∧
      Pairwise fun i j ↦ Disjoint (X i ×ˢ Y i) (X j ×ˢ Y j) := by
  let P := G.surface
  let F := D.frame
  obtain ⟨U,hU,ds⟩ := exists_disjoint_open_neighborhoods (fun q ↦ (F q).rectangle)
    (fun _ ↦ isClosed_Icc.prod isClosed_Icc) (fun q ↦ ⟨((F q).left,(F q).bottom),⟨le_rfl,(F q).width_pos.le⟩,
      le_rfl,(F q).height_pos.le⟩) D.disjoint_frames
  let core := range P.location
  let inner q := Ioo (F q).left (F q).right ×ˢ (univ : Set ℝ)
  let V q := ((U q \ B) \ (core \ inner q)) ∩ (univ ×ˢ Ioo (0 : ℝ) 1)
  have op q : IsOpen (V q) := (((hU q).1.sdiff finite.isClosed).sdiff
    (P.isCompact_projected_cores.isClosed.sdiff (isOpen_Ioo.prod isOpen_univ))).inter
      (isOpen_univ.prod isOpen_Ioo)
  have sub q : (F q).rectangle ⊆ V q := by
    intro x hx
    have bounds := Event.bounds_in_open_slab (D := D) (.coupon q) trivial
    refine ⟨⟨⟨(hU q).2 hx,disjoint_left.mp (off q) hx⟩,?_⟩,mem_univ _,
      bounds.1.trans_le hx.2.1,hx.2.2.trans_lt bounds.2⟩
    rintro ⟨⟨p,rfl⟩,bad⟩
    obtain ⟨e,i,rfl⟩ := D.exists_couponCorePoint_of_mem_rectangle q p hx
    exact bad ⟨(D.couponCorePoint_location q e i).1,mem_univ _⟩
  choose X Y hx hy sx sy box using fun q ↦
    generalized_tube_lemma isCompact_Icc isCompact_Icc (op q) (sub q)
  refine ⟨X,Y,fun q ↦ ⟨hx q,hy q,sx q,sy q,?_,?_,?_⟩,?_⟩
  · exact fun z hz ↦ (box q (show ((F q).left,z) ∈ X q ×ˢ Y q from
        ⟨sx q ⟨le_rfl,(F q).width_pos.le⟩,hz⟩)).2.2
  · exact disjoint_left.mpr fun _ h ↦ (box q h).1.1.2
  · intro p hp
    by_contra bad
    exact (box q hp).1.2 ⟨mem_range_self p,fun h ↦ bad h.1⟩
  · exact fun _ _ hn ↦ (ds hn).mono (fun _ h ↦ (box _ h).1.1.1) (fun _ h ↦ (box _ h).1.1.1)

end StandardProjection

end Turaev94.RibbonGraphs
