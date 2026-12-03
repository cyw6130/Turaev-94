/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection

/-!
# Depth separation and exclusion of crossings at band ends

Evaluation of core parameters in space is injective on their disjoint union.
Consequently, any coincident points in the picture have distinct depths unless
their parameters agree. Free ends lie on the boundary planes where all depths
are zero. A flat coupon with the prescribed contacts also imposes one common
depth there. These facts apply before choosing generic heights.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem band_core_mem (b : Fin G.bands) {u : ℝ} (hu : u ∈ Icc 0 1) :
    G.coreCurve (.inl b) u ∈ (G.band b).support :=
  ⟨(1/2,u), ⟨by norm_num, hu⟩, rfl⟩

private theorem annulus_core_mem (a : Fin G.annuli) {u : ℝ} (hu : u ∈ Ico 0 1) :
    G.coreCurve (.inr a) u ∈ (G.annulus a).support :=
  ⟨(u,1/2), ⟨⟨hu.1,hu.2.le⟩, by norm_num⟩, rfl⟩

theorem core_mem_support (p : G.CorePoint) : G.coreCurve p.1 p.2 ∈ G.support := by
  obtain ⟨b | a,u⟩ := p
  · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨b,G.band_core_mem b u.property⟩))
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a,G.annulus_core_mem a u.property⟩))

/-- Core parameters include the annular seam exactly once. Distinct parameters
represent distinct points of the embedded collection, also at the ends of bands. -/
theorem injective_corePoint :
    Function.Injective (fun p : G.CorePoint ↦ G.coreCurve p.1 p.2) := by
  rintro ⟨b | a,u⟩ ⟨d | c,v⟩ h
  all_goals dsimp only at h
  · obtain rfl : b = d := by
      by_contra ne
      exact disjoint_left.mp (G.disjoint_bands ne)
        (G.band_core_mem b u.property) (h.symm ▸ G.band_core_mem d v.property)
    have he := (G.band b).embedding (show ((1/2 : ℝ), u.val) ∈ unitSquare from
      ⟨by norm_num,u.property⟩) (show ((1/2 : ℝ), v.val) ∈ unitSquare from
      ⟨by norm_num,v.property⟩) h
    obtain rfl : u = v := Subtype.ext (congrArg Prod.snd he)
    rfl
  · exact (disjoint_left.mp (G.band_annulus b c) (G.band_core_mem b u.property)
      (h.symm ▸ G.annulus_core_mem c v.property)).elim
  · exact (disjoint_left.mp (G.band_annulus d a) (G.band_core_mem d v.property)
      (h ▸ G.annulus_core_mem a u.property)).elim
  · obtain rfl : a = c := by
      by_contra ne
      exact disjoint_left.mp (G.disjoint_annuli ne)
        (G.annulus_core_mem a u.property) (h.symm ▸ G.annulus_core_mem c v.property)
    have he := (G.annulus a).embedding (show (u.val, (1/2 : ℝ)) ∈ Ico 0 1 ×ˢ Icc 0 1 from
      ⟨u.property,by norm_num⟩) (show (v.val, (1/2 : ℝ)) ∈ Ico 0 1 ×ˢ Icc 0 1 from
      ⟨v.property,by norm_num⟩) h
    obtain rfl : u = v := Subtype.ext (congrArg Prod.fst he)
    rfl

/-- The depth separation field of a standard projection holds on every ribbon surface. -/
theorem depthCoord_ne_of_location_eq {p q : G.CorePoint} (hne : p ≠ q)
    (he : G.location p = G.location q) : G.depthCoord p ≠ G.depthCoord q := by
  intro hd
  have hx := congrArg Prod.fst he
  have hz := congrArg Prod.snd he
  exact hne (G.injective_corePoint (Prod.ext hx (Prod.ext hd hz)))

private theorem depth_eq_zero_on_boundary (p : G.CorePoint)
    (hz : (G.location p).2 = 0 ∨ (G.location p).2 = 1) : G.depthCoord p = 0 := by
  let x := G.coreCurve p.1 p.2
  have hs : (x.1, x.2.1, x.2.2) ∈ G.support := G.core_mem_support p
  change x.2.2 = 0 ∨ x.2.2 = 1 at hz
  rcases hz with h | h
  · rw [h] at hs
    obtain ⟨_, hi⟩ := (G.mem_bottom_iff _ _).mp hs
    exact hi.2.1
  · rw [h] at hs
    obtain ⟨_, hi⟩ := (G.mem_top_iff _ _).mp hs
    exact hi.2.1

private theorem coupon_mem_of_attached {p : G.CorePoint} {c : Fin G.coupons}
    (h : G.AttachedAt p c) : G.coreCurve p.1 p.2 ∈ (G.coupon c).support := by
  obtain ⟨b | a,u⟩ := p
  · obtain ⟨e, side, i, ht, he⟩ := h
    exact ((G.band_coupon b c _).mpr ⟨e,side,i,he,1/2,by norm_num,by
      change _ = (G.band b).param (1/2, u.val)
      rw [ht]⟩).2
  · exact h.elim

/-- A crossing can only use interior parameters when each coupon is flat and
the projected core meets its rectangle precisely at the attached ends. -/
theorem interior_of_overcrossing (frame : Fin G.coupons → CouponFrame)
    (flat : ∀ c, (frame c).Realizes (G.coupon c))
    (contacts : ∀ p c, G.location p ∈ (frame c).rectangle ↔ G.AttachedAt p c)
    {p q : G.CorePoint} (hc : G.Overcrossing p q) :
    G.InteriorParameter p ∧ G.InteriorParameter q := by
  suffices one : ∀ a b : G.CorePoint, G.location a = G.location b →
      G.depthCoord a ≠ G.depthCoord b → G.InteriorParameter a from
    ⟨one p q hc.1 hc.2.ne, one q p hc.1.symm hc.2.ne'⟩
  intro a b hl hd
  obtain ⟨i | j, u⟩ := a
  · have end_impossible (e : Base) (hu : u.val = e.coordinate) : False := by
      let p : G.CorePoint := ⟨.inl i,u⟩
      have base : G.coreCurve p.1 p.2 ∈ (G.band i).base e :=
        ⟨1/2,by norm_num,by change _ = (G.band i).param (1/2,u.val); rw [hu]⟩
      have free (h : (G.location p).2 = 0 ∨ (G.location p).2 = 1) : False := by
        apply hd
        exact (G.depth_eq_zero_on_boundary p h).trans
          (G.depth_eq_zero_on_boundary b (hl ▸ h)).symm
      cases he : G.ends (i,e) with
      | input k =>
        rw [G.base_eq, he] at base
        exact free (Or.inl base.2.2)
      | output k =>
        rw [G.base_eq, he] at base
        exact free (Or.inr base.2.2)
      | coupon c side k =>
        have ha : G.AttachedAt p c := ⟨e, side, k, hu, he⟩
        have hb := (contacts b c).mp (hl ▸ (contacts p c).mpr ha)
        have depth (v : G.CorePoint) (hv : G.AttachedAt v c) :
            G.depthCoord v = (frame c).depth := by
          have hm := G.coupon_mem_of_attached hv
          rw [(flat c).1] at hm
          exact hm.2
        exact hd ((depth p ha).trans (depth b hb).symm)
    have ht : u.val ∈ Icc (0 : ℝ) 1 := u.property
    exact ⟨ht.1.lt_of_ne (fun h ↦ end_impossible .bottom h.symm),
      ht.2.lt_of_ne (fun h ↦ end_impossible .top h)⟩
  · trivial

end Turaev94.RibbonGraphs.RibbonSurface
