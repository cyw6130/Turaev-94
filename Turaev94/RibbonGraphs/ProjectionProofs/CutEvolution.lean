/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
public import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness
import Turaev94.RibbonGraphs.ProjectionProofs.OrderedSheets
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Evolution of regular horizontal cuts

At a regular interior level, height has a local inverse on each branch. Compactness of
the closed parameter intervals excludes additional sheets near the level. Following these
inverse branches preserves horizontal order and the sign of each directed color.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Filter Set
open scoped ContDiff Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
variable {z : ℝ} (L : CutContext G z univ)

namespace CutContext

/-- Near a regular cut through interior parameters, each nearby complete cut has the
same ordered list of signed colors. -/
theorem eventually_exists_colors_eq
    (interiorParam : ∀ p ∈ L.points, G.surface.InteriorParameter p) :
    ∀ᶠ w in 𝓝 z, ∃ M : CutContext G w univ, M.colors = L.colors := by
  have sides (side : Base) :
      ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ M : CutContext G w univ, M.colors = L.colors := by
    rw [← L.colors_regularPoints]
    refine eventually_exists_cutContext_of_ordered_branches side L.regularPoints ?_ ?_
      (L.ordered_regularPoints side)
    · intro b hb
      have hp := (L.mem_regularPoints b).mp hb
      exact ⟨((L.complete _).mp hp).1,interiorParam _ hp⟩
    · intro q hq
      have hp := (L.complete q).mpr ⟨hq,mem_univ _⟩
      exact ⟨⟨q,L.regular q hp⟩,(L.mem_regularPoints _).mpr hp,rfl⟩
  have below := eventually_nhdsWithin_iff.mp (sides .bottom)
  have above := eventually_nhdsWithin_iff.mp (sides .top)
  filter_upwards [below,above] with w lo hi
  rcases lt_trichotomy w z with hw | rfl | hw
  · exact lo hw
  · exact ⟨L,rfl⟩
  · exact hi hw

end CutContext

variable {D : StandardProjection G}

/-- An interior height outside every coupon interval meets bands away from their bases. -/
theorem interiorParameter_of_height_off_coupons {z : ℝ} (hz : z ∈ Ioo 0 1)
    (off : ∀ q, z ∉ Icc (D.frame q).bottom (D.frame q).top)
    (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = z) :
    G.surface.InteriorParameter p := by
  obtain ⟨b | a, u⟩ := p
  · let p : G.surface.CorePoint := ⟨.inl b, u⟩
    have away (e : Base) (h : u.val = e.coordinate) : False := by
      have hb : G.surface.coreCurve p.1 p.2 ∈ (G.surface.band b).base e := by
        refine ⟨1/2, by norm_num, ?_⟩
        change _ = (G.surface.band b).param (1/2, u.val)
        rw [h]
      rw [G.surface.base_eq] at hb
      cases port : G.surface.ends (b,e) with
      | input i =>
        rw [port] at hb
        exact hz.1.ne' (hp.symm.trans hb.2.2)
      | output i =>
        rw [port] at hb
        exact hz.2.ne (hp.symm.trans hb.2.2)
      | coupon q side i =>
        have ha : G.surface.AttachedAt p q := ⟨e,side,i,h,port⟩
        have hm := (D.coupon_contacts p q).mpr ha
        exact off q (hp ▸ hm.2)
    have hu : u.val ∈ Icc (0 : ℝ) 1 := u.property
    exact ⟨hu.1.lt_of_ne (fun h ↦ away .bottom h.symm), hu.2.lt_of_ne (away .top)⟩
  · trivial

/-- An event-free height in the open slab meets every band away from its bases. -/
theorem interiorParameter_of_no_event {z : ℝ} (hz : z ∈ Ioo 0 1)
    (free : ∀ e : Event G, e.Occurs → z ∉ Icc (e.lower D) (e.upper D))
    (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = z) :
    G.surface.InteriorParameter p :=
  interiorParameter_of_height_off_coupons hz (fun q ↦ free (.coupon q) trivial) p hp

/-- An event-free line carries a complete regular cut. -/
theorem IsGeneric.nonempty_cutContext_of_no_event (h : D.IsGeneric) {z : ℝ}
    (free : ∀ e : Event G, e.Occurs → z ∉ Icc (e.lower D) (e.upper D)) :
    Nonempty (CutContext G z univ) := by
  apply h.nonempty_cutContext
  · intro p hp _ ht
    rcases h.critical_extremum p ht with hm | hm
    · exact free (.minimum p) hm ⟨hp.le, hp.ge⟩
    · exact free (.maximum p) hm ⟨hp.le, hp.ge⟩
  · intro p hp q hq hx
    have hl : G.surface.location p = G.surface.location q := Prod.ext hx (hp.1.trans hq.1.symm)
    by_contra ne
    rcases lt_or_gt_of_ne (D.separated_depth p q ne hl) with hd | hd
    · exact free (.crossing p q) ⟨hl,hd⟩ ⟨hp.1.le, hp.1.ge⟩
    · exact free (.crossing q p) ⟨hl.symm,hd⟩ ⟨hq.1.le, hq.1.ge⟩

/-- The ordered colors agree at any two regular interior cuts with no intervening
event. For a coupon the entire height interval of its rectangle is excluded. -/
theorem IsGeneric.colors_eq_of_no_event (h : D.IsGeneric) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < a) (hb : b < 1)
    (free : ∀ w ∈ Icc a b, ∀ e : Event G, e.Occurs → w ∉ Icc (e.lower D) (e.upper D))
    (L : CutContext G a univ) (M : CutContext G b univ) : L.colors = M.colors := by
  let J := Icc a b
  let cut (u : J) := (h.nonempty_cutContext_of_no_event (free u u.property)).some
  let word (u : J) := (cut u).colors
  have constancy : IsLocallyConstant word := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    have near := (cut u).eventually_exists_colors_eq (fun p hp ↦ interiorParameter_of_no_event
      ⟨ha.trans_le u.property.1, u.property.2.trans_lt hb⟩ (free u u.property) p
      (((cut u).complete p).mp hp).1)
    filter_upwards [((continuous_subtype_val (p := fun u ↦ u ∈ J)).continuousAt
      (x := u)).eventually near] with v ⟨V, hV⟩
    exact (congrArg CutContext.colors (Subsingleton.elim (cut v) V)).trans hV
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let lo : J := ⟨a, le_rfl, hab⟩
  let hi : J := ⟨b, hab, le_rfl⟩
  exact (congrArg CutContext.colors (Subsingleton.elim L (cut lo))).trans
    ((constancy.apply_eq_of_preconnectedSpace lo hi).trans
      (congrArg CutContext.colors (Subsingleton.elim (cut hi) M)))

end Turaev94.RibbonGraphs.StandardProjection
