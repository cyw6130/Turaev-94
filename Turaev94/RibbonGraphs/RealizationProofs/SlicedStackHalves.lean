/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackCores
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedCoreFeatures

/-!
# The two projected halves of a stack

Choose collar margins inside both the flat free collars and the event-free
margins. A central level belonging to an input event has exactly the
compressed core points of that input. Throughout the intervening collar
the entire stack has depth zero.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t a b : List (SignedColor C)}
    {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
    {K : ColoredRibbonSurface C a b} {D : StandardProjection G} {E : StandardProjection H}

/-- Core and coupon inclusions of one vertically compressed half. -/
structure StackHalf (D : StandardProjection G) (K : ColoredRibbonSurface C a b)
    (plane : Base) (offset margin : ℝ) where
  point : G.surface.CorePoint → K.surface.CorePoint
  compare : ∀ p, CoreCompression G K plane offset margin p (point p)
  coupon : Fin G.surface.coupons → Fin K.surface.coupons
  coupon_data : ∀ i, CompressedCoupon G K offset i (coupon i)
  away : ∀ e : Event G, e.Occurs → ∀ z ∈ Icc (e.lower D) (e.upper D), margin < plane.atDistance z
  fiber : ∀ z ∈ Icc (0:ℝ) 1, margin < plane.atDistance z →
    ∀ q : K.surface.CorePoint, (K.surface.location q).2 = offset+z/2 → ∃ p, point p = q
  flat : ∀ z ∈ Icc (0:ℝ) 1, plane.atDistance z ≤ margin →
    ∀ q : K.surface.CorePoint, (K.surface.location q).2 = offset+z/2 → K.surface.depthCoord q = 0

namespace RibbonSurface

theorem core_level_mem (S : RibbonSurface k l) (p : S.CorePoint) :
    (S.location p).2 ∈ Icc (0:ℝ) 1 := S.in_slab _ (S.coreCurve_mem_support p)

end RibbonSurface

private theorem eq_of_compressions {e o m} {p : G.surface.CorePoint} {q u : K.surface.CorePoint}
    (f : CoreCompression G K e o m p q) (g : CoreCompression G K e o m p u)
    (far : m < e.atDistance (G.surface.location p).2) : q = u :=
  K.surface.coreCurve_injective ((f.point_eq far).trans (g.point_eq far).symm)

private theorem exists_flat_margin (G : ColoredRibbonSurface C r s) (D : StandardProjection G)
    (hg : D.IsGeneric) (plane : Base) :
    ∃ m > 0, (∀ e : Event G, e.Occurs → ∀ z ∈ Icc (e.lower D) (e.upper D), m < plane.atDistance z) ∧
      ∀ p ∈ G.surface.support, plane.atDistance p.2.2 ≤ m → p.2.1 = 0 := by
  obtain ⟨v,hv,_,events⟩ := hg.exists_event_margin
  obtain ⟨d,hd,_,lo,hi⟩ := G.surface.collars
  let m := min (v/2) d
  have mv : m < v := (min_le_left ..).trans_lt (by linarith)
  have md : m ≤ d := min_le_right ..
  refine ⟨m,lt_min (half_pos hv) hd,?_,?_⟩
  · intro e he z hz
    obtain ⟨l,u⟩ := events e he
    cases plane <;> simp only [Base.atDistance,Base.coordinate,Base.inwardSign] <;> linarith [hz.1,hz.2]
  · intro p hp hz
    have hs := G.surface.in_slab _ hp
    cases plane with
    | bottom =>
      obtain ⟨_,hi⟩ := (lo p ⟨hs.1,by simpa [Base.atDistance,Base.coordinate,Base.inwardSign] using hz.trans md⟩).mp hp
      exact hi.2.1
    | top =>
      simp only [Base.atDistance,Base.coordinate,Base.inwardSign] at hz
      obtain ⟨_,hi⟩ := (hi p ⟨by linarith,hs.2⟩).mp hp
      exact hi.2.1

/-- Choose a stacked surface and both core inclusions, with flat collars
and the original coupon numbering supplied by the stack matching. -/
theorem exists_stack_halves (d : SlicedProjection D) (f : SlicedProjection E) :
    ∃ (m : ℝ) (K : ColoredRibbonSurface C r t) (S : StackedRepresentative G H K)
      (L : StackHalf D K .top 0 m) (U : StackHalf E K .bottom (1/2) m),
      0 < m ∧ (∀ i, L.coupon i = S.coupons (.inl i)) ∧ (∀ i, U.coupon i = S.coupons (.inr i)) ∧
      ∀ q, (∃ p, Nonempty (CoreCompression G K .top 0 m p q)) ∨
        ∃ p, Nonempty (CoreCompression H K .bottom (1/2) m p q) := by
  obtain ⟨l,hl,levents,lflat⟩ := exists_flat_margin G D d.generic .top
  obtain ⟨u,hu,uevents,uflat⟩ := exists_flat_margin H E f.generic .bottom
  let m := min l u
  have hm : 0 < m := lt_min hl hu
  have ml : m ≤ l := min_le_left ..
  have mu : m ≤ u := min_le_right ..
  obtain ⟨K,⟨S⟩,lo,hi,cases⟩ := exists_stack_core_compression G H hm hm
  choose lp lc using lo
  choose up uc using hi
  have flat (q : K.surface.CorePoint) (h₁ : 1-m ≤ 2*(K.surface.location q).2)
      (h₂ : 2*(K.surface.location q).2 ≤ 1+m) : K.surface.depthCoord q = 0 := by
    let x := K.surface.coreCurve q.1 q.2.val
    have hx : x ∈ stackedSupport G.surface H.surface := S.support ▸ K.surface.coreCurve_mem_support q
    obtain ⟨p,hp,he⟩|⟨p,hp,he⟩ := hx
    all_goals have lev := congrArg (fun v : Space ↦ v.2.2) he
    · change 0+p.2.2/2 = (K.surface.location q).2 at lev
      exact (congrArg (fun v : Space ↦ v.2.1) he).symm.trans
        (lflat p hp (by change 1+p.2.2*(-1) ≤ l; linarith))
    · change 1/2+p.2.2/2 = (K.surface.location q).2 at lev
      exact (congrArg (fun v : Space ↦ v.2.1) he).symm.trans
        (uflat p hp (by change 0+p.2.2*1 ≤ u; linarith))
  let L : StackHalf D K .top 0 m := {
    point := lp
    compare := fun p ↦ (lc p).some
    coupon := fun i ↦ S.coupons (.inl i)
    coupon_data := S.lower_coupon
    away := fun a ha z hz ↦ ml.trans_lt (levents a ha z hz)
    fiber := by
      intro z hz far q hq
      change m < 1+z*(-1) at far
      obtain ⟨p,⟨c⟩⟩|⟨p,⟨c⟩⟩ := cases q
      · refine ⟨p,eq_of_compressions (lc p).some c ?_⟩
        change m < 1+_*(-1)
        linarith [c.level]
      · linarith [c.level,(H.surface.core_level_mem p).1]
    flat := by
      intro z hz h q hq
      change 1+z*(-1) ≤ m at h
      exact flat q (by linarith) (by linarith [hz.2]) }
  let U : StackHalf E K .bottom (1/2) m := {
    point := up
    compare := fun p ↦ (uc p).some
    coupon := fun i ↦ S.coupons (.inr i)
    coupon_data := S.upper_coupon
    away := fun a ha z hz ↦ mu.trans_lt (uevents a ha z hz)
    fiber := by
      intro z hz far q hq
      change m < 0+z*1 at far
      obtain ⟨p,⟨c⟩⟩|⟨p,⟨c⟩⟩ := cases q
      · linarith [c.level,(G.surface.core_level_mem p).2]
      · refine ⟨p,eq_of_compressions (uc p).some c ?_⟩
        change m < 0+_*1
        linarith [c.level]
    flat := by
      intro z hz h q hq
      change 0+z*1 ≤ m at h
      exact flat q (by linarith [hz.1]) (by linarith) }
  exact ⟨m,K,S,L,U,hm,fun _ ↦ rfl,fun _ ↦ rfl,cases⟩

end

end Turaev94.RibbonGraphs
