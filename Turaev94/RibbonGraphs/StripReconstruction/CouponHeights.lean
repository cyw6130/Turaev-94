/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Coupon
public import Turaev94.RibbonGraphs.Juxtaposition
import Turaev94.RibbonGraphs.RealizationProofs.SlicedSeparation
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices

/-!
# Heights of coupons in single-event strips

An increasing change of height can place the unique coupon of an elementary
graph above any interior level. The colored graph remains isotopic to the
original and its complete slicing reads the same word. Horizontal
juxtaposition preserves the base heights of its coupons, so a matching of
the raised coupon with the canonical model must change height.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}

/-- The bottom or top height of a coupon is an invariant of an endpoint matching
which preserves levels in the slab. -/
theorem ColoredMatching.coupon_baseHeight_eq {I : AmbientIsotopy} (m : ColoredMatching I G H)
    (hz : ∀ p ∈ slab, (I.endpoint p).2.2 = p.2.2)
    (D : StandardProjection G) (E : StandardProjection H) (q : Fin G.surface.coupons) (b : Base) :
    (D.frame q).baseHeight b = (E.frame (m.coupons q)).baseHeight b := by
  let p := (G.surface.coupon q).param (0, b.coordinate)
  have mem : p ∈ (G.surface.coupon q).base b := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have mem' : I.endpoint p ∈ (H.surface.coupon (m.coupons q)).base b :=
    m.coupon_bases q b ▸ mem_image_of_mem I.endpoint mem
  have hs := G.surface.in_slab p (.inr (mem_iUnion.mpr ⟨q, (G.surface.coupon q).base_subset_support b mem⟩))
  exact (((D.flat q).2 b ▸ mem).2.2).symm.trans <|
    (hz p hs).symm.trans (((E.flat _).2 b ▸ mem').2.2)

private theorem singleton_of_complete {D : StandardProjection G} (d : D.SlicedProjection)
    (a : Event G) (ha : a.Occurs) (h : ∀ e : Event G, e.Occurs → e = a) :
    d.slices.events = [a] := by
  have mem := (d.complete a).mpr ha
  have same (e : Event G) (he : e ∈ d.slices.events) := h e ((d.complete e).mp he)
  have ord := d.ordered
  generalize he : d.slices.events = l at mem same ord ⊢
  cases l with
  | nil => exact (List.not_mem_nil mem).elim
  | cons x xs =>
    have hx := same x List.mem_cons_self
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy := same y (List.mem_cons_of_mem _ List.mem_cons_self)
      subst y
      exact ((a.lower_le_upper D).not_gt ((List.pairwise_cons.mp ord).1 a List.mem_cons_self)).elim

namespace ElementaryCoupon

/-- Actual single-event representatives at arbitrary heights with unchanged colored
isotopy class and literal read word, for every coupon arity and label. -/
theorem exists_single_coupon_above (f : boundaryObject s ⟶ boundaryObject t)
    {z : ℝ} (hz : z < 1) :
    ∃ (G : ColoredRibbonSurface C s t) (D : StandardProjection G) (d : D.SlicedProjection)
      (q : Fin G.surface.coupons), AmbientIsotopic (coloredSurface s t f) G ∧
        d.readWord = (slicing f).readWord ∧ d.slices.events = [.coupon q] ∧
        ∀ r, z < (D.frame r).bottom := by
  let A := coloredSurface s t f
  let P := projection f
  obtain ⟨I, d, word, _, _, above⟩ := (slicing f).exists_separating_deformation (slicing f)
    (start := 1/2) (finish := z) (by norm_num) hz
  let q : Fin (I.graph A).surface.coupons := (0 : Fin 1)
  refine ⟨I.graph A, I.projection A P, d, q, I.ambientIsotopic_mapColoredSurface A I.collared,
    word, singleton_of_complete d (.coupon q) trivial ?_, fun r ↦ (above (.coupon r) trivial).1⟩
  intro e he
  obtain ⟨e, rfl⟩ := (I.events A).surjective e
  exact congrArg (I.events A) (event_eq_coupon f e ((I.event_occurs A e).mp he))

private theorem height_at_origin (f : boundaryObject s ⟶ boundaryObject t) :
    (((coloredSurface s t f).surface.coupon (0 : Fin 1)).param (0,0)).2.2 = 1/3 := by
  change ((couponBox s.length t.length).point (0,0)).2.2 = 1/3
  rw [FlatBox.point_apply]
  exact add_eq_left.mpr (mul_zero _)

/-- The single scalar coupon can lie wholly above the canonical model. Even
placing empty vertical contexts on both sides of the model cannot identify it
with this representative by a level-preserving relative isotopy. -/
theorem exists_single_coupon_without_level_preserving_matching
    (f : boundaryObject ([] : List (SignedColor C)) ⟶ boundaryObject ([] : List (SignedColor C))) :
    ∃ (G : ColoredRibbonSurface C [] []) (D : StandardProjection G) (d : D.SlicedProjection)
      (q : Fin G.surface.coupons), AmbientIsotopic (coloredSurface [] [] f) G ∧
        d.readWord = (slicing f).readWord ∧ d.slices.events = [.coupon q] ∧
        ∀ (L K : ColoredRibbonSurface C [] []),
          IsJuxtaposition (verticalTangle []).val (coloredSurface [] [] f) L →
          IsJuxtaposition L (verticalTangle []).val K →
          ∀ I : AmbientIsotopy, (∀ p ∈ slab, (I.endpoint p).2.2 = p.2.2) →
            IsEmpty (ColoredMatching I K G) := by
  obtain ⟨G, D, d, q, iso, word, events, above⟩ := exists_single_coupon_above f
    (z := 3/4) (by norm_num)
  refine ⟨G, D, d, q, iso, word, events, fun L K ⟨l⟩ ⟨k⟩ I hz ↦ ⟨fun m ↦ ?_⟩⟩
  let j := l.coupons (.inr (0 : Fin 1))
  let i := k.coupons (.inl j)
  let p := (K.surface.coupon i).param (0,0)
  have hu : ((0,0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h₁ := congrArg (fun x : Space ↦ x.2.2) (l.right.coupon (0 : Fin 1) (0,0) hu)
  have h₂ := congrArg (fun x : Space ↦ x.2.2) (k.left.coupon j (0,0) hu)
  have height : p.2.2 = 1/3 := h₂.trans (h₁.trans (height_at_origin f))
  have mem : p ∈ (K.surface.coupon i).base .bottom := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hs := K.surface.in_slab p (.inr (mem_iUnion.mpr ⟨i, (K.surface.coupon i).base_subset_support _ mem⟩))
  have moved : I.endpoint p ∈ (G.surface.coupon (m.coupons i)).base .bottom :=
    m.coupon_bases i .bottom ▸ mem_image_of_mem I.endpoint mem
  have e : (D.frame (m.coupons i)).bottom = 1/3 :=
    ((((D.flat _).2 .bottom ▸ moved).2.2).symm.trans (hz p hs)).trans height
  have h := above (m.coupons i)
  rw [e] at h
  norm_num at h

end ElementaryCoupon

end Turaev94.RibbonGraphs
