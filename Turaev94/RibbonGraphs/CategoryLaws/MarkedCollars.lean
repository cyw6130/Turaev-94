/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.DirectedCollars
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Simultaneous collars for the oriented and directed ribbon families

In the top collar the sign of the transverse depth component determines
the positive orientation. The directed slot edges are constant in height
and every coupon lies strictly below the collar.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s : List (SignedColor C)}

/-- A single top collar for the colored ribbon families, the directed sides, and all coupons. -/
theorem ColoredRibbonSurface.exists_marked_top_collar (G : ColoredRibbonSurface C r s) :
    ∃ d > 0, d < 1 ∧
      (∀ (V : C) (p q a b : Space), p ∈ slab → q ∈ slab → 1-d ≤ p.2.2 → 1-d ≤ q.2.2 →
        p.1 = q.1 → p.2.1 = q.2.1 → a.2.1 = b.2.1 →
          ((p,a) ∈ G.orientedRibbons V ↔ (q,b) ∈ G.orientedRibbons V)) ∧
      (∀ (p q : Space), p.2.2 ∈ Ioo 0 1 → q.2.2 ∈ Ioo 0 1 → 1-d ≤ p.2.2 → 1-d ≤ q.2.2 →
        p.1 = q.1 → p.2.1 = q.2.1 → (p ∈ G.surface.ribbonSides ↔ q ∈ G.surface.ribbonSides)) ∧
      ∀ i, ∀ x ∈ (G.surface.coupon i).support, x.2.2 < 1-d := by
  obtain ⟨u,hu,_,pieces⟩ := G.surface.exists_piece_collar .top
  obtain ⟨v,hv,sides⟩ := G.surface.exists_ribbonSides_collar .top
  let d := min 1 (min u v)/2
  have one : d < 1 := by dsimp [d]; linarith [min_le_left (1:ℝ) (min u v)]
  have du : d < u := by dsimp [d]; linarith [(min_le_right (1:ℝ) (min u v)).trans (min_le_left ..)]
  have dv : d < v := by dsimp [d]; linarith [(min_le_right (1:ℝ) (min u v)).trans (min_le_right ..)]
  have dist {z : ℝ} (hz : z ≤ 1) (near : 1-d ≤ z) : |z-1| ≤ d := by
    rw [abs_of_nonpos (sub_nonpos.mpr hz)]
    linarith
  have member (V : C) (p a : Space) (hp : p ∈ slab) (hn : 1-d ≤ p.2.2) :
      (p,a) ∈ G.orientedRibbons V ↔ ∃ i, G.bandColor i = V ∧ G.surface.bandSlot .top i p.1 p.2.1 a.2.1 := by
    have cp := pieces p hp ((dist hp.2 hn).trans_lt du)
    constructor
    · rintro ⟨b|i,hi,hy⟩
      · exact ⟨b,hi,(cp.1 b a).mp hy⟩
      · exact (cp.2.1 i ((G.surface.annulus i).fst_mem_of_mem_orientedSupport hy)).elim
    · rintro ⟨i,hi,hy⟩
      exact ⟨.inl i,hi,(cp.1 i a).mpr hy⟩
  refine ⟨d,half_pos (lt_min zero_lt_one (lt_min hu hv)),one,?_,?_,?_⟩
  · intro V p q a b hp hq pn qn x y u
    rw [member V p a hp pn,member V q b hq qn,x,y,u]
  · rintro ⟨x,y,z⟩ ⟨x',y',w⟩ hz hw zNear wNear xx yy
    change x=x' at xx
    change y=y' at yy
    subst x' y'
    exact sides _ _ _ _ hz hw ((dist hz.2.le zNear).trans_lt dv) ((dist hw.2.le wNear).trans_lt dv)
  · intro i x hx
    by_contra! h
    have hz := G.surface.in_slab _ (G.surface.coupon_subset _ hx)
    exact (pieces x hz ((dist hz.2 h).trans_lt du)).2.2 i hx

end Turaev94.RibbonGraphs

