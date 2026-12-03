/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.CategoryLaws.RectangleInterior
public import Turaev94.RibbonGraphs.CategoryLaws.PieceCollars
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# The two lateral edges in a vertical boundary collar

In the open collar the incident band and the standard vertical rectangle
have the same support germ. Their parameter interiors therefore agree.
No base of a band occurs in this open collar, so physical width endpoints
are exactly the images of the lateral parameter edges.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology

/-- The lateral parameter edge complementary to the directed side. -/
def Band.oppositeSide (B : Band) : Set Space :=
  (fun z ↦ B.param (if B.start = .bottom then 0 else 1,z)) '' Icc 0 1

/-- A point belongs to a lateral edge exactly when its parameter width is an endpoint. -/
theorem Band.mem_side_union_iff (B : Band) (x : Space) :
    x ∈ B.directedSide ∪ B.oppositeSide ↔
      ∃ p ∈ unitSquare, B.param p = x ∧ (p.1 = 0 ∨ p.1 = 1) := by
  have fixedWidth (c : ℝ) (hc : c = 0 ∨ c = 1) {z : ℝ} (hz : z ∈ Icc 0 1) :
      (c,z) ∈ unitSquare := ⟨by rcases hc with rfl|rfl <;> norm_num,hz⟩
  constructor
  · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
    · exact ⟨_,fixedWidth _ (by split_ifs <;> simp) hz,rfl,by split_ifs <;> simp⟩
    · exact ⟨_,fixedWidth _ (by split_ifs <;> simp) hz,rfl,by split_ifs <;> simp⟩
  · rintro ⟨⟨c,z⟩,hp,rfl,h⟩
    rcases h with hc|hc <;> change c = _ at hc <;> subst c <;>
      by_cases hb : B.start = .bottom <;> simp only [mem_union,Band.directedSide,Band.oppositeSide,hb,
        ite_true,ite_false] <;> first | exact Or.inl ⟨z,hp.2,rfl⟩ | exact Or.inr ⟨z,hp.2,rfl⟩

private theorem slot_germ (G : RibbonSurface k l) (e : Base) (i : Fin (e.slots k l)) :
    ∃ d > 0, ∀ p : Space, p.2.2 ∈ Ioo 0 1 → |p.2.2-e.coordinate| < d → p ∈ standardInterval i p.2.2 →
      ∀ᶠ x in 𝓝 p, x ∈ (G.band (G.freeEnd e i).1).support ↔ x ∈ (verticalBand i .bottom).support := by
  obtain ⟨a,ha,ca⟩ := G.exists_collar_at_plane e
  obtain ⟨b,hb,cb⟩ := G.exists_freeEnd_collar e i
  let K := ⋃ j : {j : Fin (e.slots k l) // j ≠ i}, (verticalBand j.val .bottom).support
  have closed : IsClosed K := isClosed_iUnion_of_finite fun j ↦ (verticalBand j.val .bottom).isCompact_support.isClosed
  refine ⟨min a b,lt_min ha hb,fun p hp near slot ↦ ?_⟩
  have avoid : p ∉ K := by
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp ((verticalSurface fun _ : Fin (e.slots k l) ↦ .bottom).disjoint_bands j.property)
      hj ((mem_verticalBand_iff i .bottom p).mpr ⟨slot,⟨hp.1.le,hp.2.le⟩⟩)
  have hx : ∀ᶠ x in 𝓝 p, x ∉ K := closed.isOpen_compl.mem_nhds avoid
  have openSlab : IsOpen {x : Space | x.2.2 ∈ Ioo (0:ℝ) 1} := isOpen_Ioo.preimage continuous_snd.snd
  have openNear : IsOpen {x : Space | |x.2.2-e.coordinate| < min a b} :=
    isOpen_lt (continuous_snd.snd.sub continuous_const).abs continuous_const
  filter_upwards [hx,openSlab.mem_nhds hp,openNear.mem_nhds near] with x off xin xnear
  have hz : x ∈ slab := ⟨xin.1.le,xin.2.le⟩
  have hn : |x.2.2-e.coordinate| ≤ min a b := le_of_lt xnear
  rw [mem_verticalBand_iff]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (ca x hz (hn.trans (min_le_left ..))).mp (G.band_subset _ h)
    by_cases eq : j = i
    · exact ⟨eq ▸ hj,hz⟩
    · exact (off (mem_iUnion.mpr ⟨⟨j,eq⟩,(mem_verticalBand_iff _ _ _).mpr ⟨hj,hz⟩⟩)).elim
  · intro h
    exact (cb x hz (hn.trans (min_le_right ..)) h.1).1

/-- On a free slot in the open collar, lateral band edges are precisely the two vertical lines. -/
theorem RibbonSurface.exists_freeEnd_edge_collar (G : RibbonSurface k l) (e : Base)
    (i : Fin (e.slots k l)) :
    ∃ d > 0, ∀ p : Space, p.2.2 ∈ Ioo 0 1 → |p.2.2-e.coordinate| < d → p ∈ standardInterval i p.2.2 →
      (p ∈ (G.band (G.freeEnd e i).1).directedSide ∪ (G.band (G.freeEnd e i).1).oppositeSide ↔
        p.1 = (i.val : ℝ) + 1 - 1/10 ∨ p.1 = (i.val : ℝ) + 1 + 1/10) := by
  let B := G.band (G.freeEnd e i).1
  obtain ⟨a,ha,ga⟩ := slot_germ G e i
  obtain ⟨b,hb,gb⟩ := G.exists_freeEnd_collar e i
  refine ⟨min a b,lt_min ha hb,fun p hp near slot ↦ ?_⟩
  have hz : p ∈ slab := ⟨hp.1.le,hp.2.le⟩
  have inc := gb p hz (near.le.trans (min_le_right ..)) slot
  obtain ⟨q,hq,eq⟩ : p ∈ B.support := inc.1
  obtain ⟨w,hw,ew⟩ := (mem_verticalBand_iff i .bottom p).mpr ⟨slot,hz⟩
  have germ := ga p hp (near.trans_le (min_le_left ..)) slot
  have interior_eq := B.toRectangle.interior_iff_of_support_germ (verticalBand i .bottom).toRectangle hq hw
    (eq.trans ew.symm) (eq ▸ germ)
  have param : rectangleParam i (w.1,w.2) = p := ew
  rw [rectangleParam_apply] at param
  have height : w.2 = p.2.2 := congrArg (fun x : Space ↦ x.2.2) param
  have width : (i.val : ℝ)+1-1/10+w.1/5 = p.1 := congrArg Prod.fst param
  have noBase (side : Base) (he : q.2 = side.coordinate) : False := by
    have bp : p ∈ B.base side := ⟨q.1,hq.1,(congrArg B.param (show (q.1,side.coordinate) = q from Prod.ext rfl he.symm)).trans eq⟩
    change p ∈ (G.band (G.freeEnd e i).1).base side at bp
    cases he' : G.ends ((G.freeEnd e i).1,side) with
    | input j => rw [G.base_eq,he'] at bp; exact hp.1.ne' bp.2.2
    | output j => rw [G.base_eq,he'] at bp; exact hp.2.ne bp.2.2
    | coupon j t k => exact inc.2.2.2 j (((G.band_coupon _ j p).mpr ⟨_,_,_,he',bp⟩).2)
  have qz : q.2 ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hq.2.1 (fun h ↦ noBase .bottom h.symm),lt_of_le_of_ne hq.2.2 (noBase .top)⟩
  have widthInterior : q.1 ∈ Ioo (0:ℝ) 1 ↔ w.1 ∈ Ioo (0:ℝ) 1 := by
    simpa only [unitSquare,interior_prod_eq,interior_Icc,mem_prod,qz,height,hp,and_true] using interior_eq
  rw [Band.mem_side_union_iff]
  constructor
  · rintro ⟨q',hq',heq,side⟩
    have same := B.embedding hq' hq (heq.trans eq.symm)
    subst q'
    by_contra! h
    have h' : w.1 ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne hw.1.1 (fun he ↦ h.1 (by linarith)),lt_of_le_of_ne hw.1.2 (fun he ↦ h.2 (by linarith))⟩
    have interior := widthInterior.mpr h'
    rcases side with he|he <;> linarith [interior.1,interior.2]
  · intro side
    refine ⟨q,hq,eq,?_⟩
    by_contra! hn
    have h' := widthInterior.mp ⟨lt_of_le_of_ne hq.1.1 hn.1.symm,lt_of_le_of_ne hq.1.2 hn.2⟩
    rcases side with he|he <;> linarith [h'.1,h'.2]

end Turaev94.RibbonGraphs

