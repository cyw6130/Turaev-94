/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutSplitParameters
public import Turaev94.RibbonGraphs.StripReconstruction.AmbientNarrowing
public import Turaev94.RibbonGraphs.StripReconstruction.SlicingTransport

/-!
# Full-width cut fibers on one narrowed representative

A single width contraction works for all bands and annuli meeting the cut.
The taper fixes the old band bases. Near every visit it has already reached
its constant scale, so the ordered graphs cover the whole cut fiber.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function CategoryTheory StandardProjection
open scoped ContDiff

/-- Smooth cut parameters in increasing order on each closed transverse fiber.
The longitudinal interval runs from base to base or through one angular turn. -/
structure MaterialCut (height : ℝ × ℝ → ℝ) (z : ℝ) where
  count : ℕ
  visit : Fin count → ℝ → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (visit j)
  ordered : ∀ u ∈ Icc (0:ℝ) 1, StrictMono fun j ↦ visit j u
  interior : ∀ u ∈ Icc (0:ℝ) 1, ∀ j, visit j u ∈ Ioo 0 1
  fiber : ∀ u ∈ Icc (0:ℝ) 1, {t ∈ Icc 0 1 | height (u,t) = z} = range (fun j ↦ visit j u)

namespace StandardProjection.SlicedProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- All material cut fibers on one isotopic sliced surface, with its original
word and a planar slab surrounding the entire cut. -/
theorem exists_sliced_material_cut (d : D.SlicedProjection) (i : d.CutIndex) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H) (v : E.SlicedProjection)
      (η : ℝ), AmbientIsotopic G H ∧ v.readWord = d.readWord ∧ v.eventExtents = d.eventExtents ∧
      0 < η ∧ (∀ q p, p ∈ (H.surface.coupon q).support → η < |p.2.2-d.cutHeight i|) ∧
      (∀ p ∈ H.surface.support, |p.2.2-d.cutHeight i| ≤ η → p.2.1 = 0) ∧
      (∀ b, Nonempty (MaterialCut (fun q ↦ ((H.surface.band b).param q).2.2) (d.cutHeight i))) ∧
      ∀ a, ∃ θ : ℝ, Nonempty (MaterialCut
        (fun q ↦ ((H.surface.annulus a).param (θ+q.2,q.1)).2.2) (d.cutHeight i)) := by
  classical
  choose m _ vb δb pb sb fb using d.exists_band_material_visits i
  choose θ off using d.exists_annulus_origin_off_cut i
  choose n _ va δa pa sa fa using fun a ↦ d.exists_annulus_material_visits i a (θ a) (off a)
  let radius := Sum.elim δb δa
  have positive (j : G.surface.Strand) : 0 < radius j := by cases j <;> first | apply pb | apply pa
  obtain ⟨δ,hδ,bound⟩ := (Set.finite_range radius).isCompact.exists_forall_le' continuous_id.continuousOn
    (by rintro _ ⟨j,rfl⟩; exact positive j)
  obtain ⟨B,E,W,v,η,word,pos,scale,margin,noCoupon,flat⟩ := d.exists_sliced_narrowed_cuts_bounded δ hδ
  let H := W.graph 1 (B.lift G)
  let w (u : ℝ) := 1/2+W.scale*(u-1/2)
  have sm : ContDiff ℝ ∞ w := by unfold w; fun_prop
  have width {u : ℝ} (hu : u ∈ Icc 0 1) : w u ∈ Icc 0 1 :=
    WidthContraction.width_mem ⟨W.scale_pos,W.scale_le_one⟩ hu
  have near (j : G.surface.Strand) {u : ℝ} (hu : u ∈ Icc 0 1) : |w u-1/2| ≤ radius j := by
    dsimp only [w]
    rw [add_sub_cancel_left,abs_mul,abs_of_pos W.scale_pos]
    exact ((mul_le_of_le_one_right W.scale_pos.le (abs_le.mpr
      ⟨by linarith only [hu.1],by linarith only [hu.2]⟩)).trans scale).trans
      (bound _ (mem_range_self (f := radius) j))
  let events := (B.eventEquiv G).trans (W.events 1 (B.lift G))
  have extents := d.eventExtents_eq_of_event_equiv v events (fun e ↦
    (W.event_occurs 1 (B.lift G) _).trans (B.event_occurs G e)) (fun e ↦
    ⟨(W.event_lower 1 (B.lift G) E _).trans (B.event_lower G D E e),
     (W.event_upper 1 (B.lift G) E _).trans (B.event_upper G D E e)⟩)
  refine ⟨H,_,v,η,ambientIsotopic_equivalence.trans (B.isotopy.ambientIsotopic_mapColoredSurface G B.collared)
    (W.ambientIsotopic_graph 1 _),word,extents,pos,?_,flat i,?_,?_⟩
  · rintro q _ ⟨p,hp,rfl⟩
    exact noCoupon i q ((G.surface.coupon q).param p) (mem_image_of_mem _ hp)
  · intro b
    refine ⟨⟨m b,fun j ↦ vb b j ∘ w,fun j ↦ ((sb b j).1.comp sm),
      fun u hu ↦ (fb b _ (near (.inl b) hu)).1,fun u hu ↦ (fb b _ (near (.inl b) hu)).2.1,?_⟩⟩
    intro u hu
    refine Eq.trans ?_ (fb b _ (near (.inl b) hu)).2.2
    ext t
    have eq (ht : t ∈ Icc 0 1) :
        ((H.surface.band b).param (u,t)).2.2 = d.cutHeight i ↔
          ((G.surface.band b).param (w u,t)).2.2 = d.cutHeight i := by
      let q := (u,t)
      let old := (G.surface.band b).param
      change (old (W.bandMap 1 q)).2.2 = d.cutHeight i ↔ (old (w u,t)).2.2 = d.cutHeight i
      have mid (x : ℝ × ℝ) (hx : x ∈ unitSquare) (hit : (old x).2.2 = d.cutHeight i) :=
        margin i b x hx (by change |(old x).2.2-d.cutHeight i| ≤ η; rw [hit,sub_self,abs_zero]; exact pos.le)
      have coord (hm : t ∈ Icc W.endMargin (1-W.endMargin)) : W.bandMap 1 q = (w u,t) :=
        Prod.ext (W.bandMap_one_middle (p := q) hm.1 hm.2) rfl
      constructor
      · intro hit
        rwa [coord (mid _ (W.bandMap_mem 1 ⟨hu,ht⟩) hit)] at hit
      · intro hit
        rwa [coord (mid _ ⟨width hu,ht⟩ hit)]
    exact and_congr_right fun ht ↦ eq ht
  · intro a
    refine ⟨θ a,⟨⟨n a,fun j ↦ va a j ∘ w,fun j ↦ ((sa a j).1.comp sm),
      fun u hu ↦ (fa a _ (near (.inr a) hu)).1,fun u hu ↦ (fa a _ (near (.inr a) hu)).2.1,?_⟩⟩⟩
    intro u hu
    refine Eq.trans ?_ (fa a _ (near (.inr a) hu)).2.2
    ext t
    change (_ ∧ ((G.surface.annulus a).param (W.annulusMap 1 (θ a+t,u))).2.2 = _) ↔ _
    rw [show W.annulusMap 1 (θ a+t,u) = (θ a+t,w u) from Prod.ext rfl (W.annulusMap_one _)]
    rfl

end StandardProjection.SlicedProjection

end Turaev94.RibbonGraphs
