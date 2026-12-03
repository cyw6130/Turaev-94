/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CouponCutsFibers
public import Turaev94.RibbonGraphs.ProjectionProofs.ExtremaCutsRanges
import Turaev94.RibbonGraphs.ProjectionProofs.CutAssembly
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Exterior branches across the height interval of a coupon

Neither vertical side of the frame meets a projected core. For an isolated
coupon, a regular cut to the left or right therefore continues all the way
from the middle to either base, with constant signed colors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- An interior parameter cannot be one of the attached band endpoints. -/
theorem _root_.Turaev94.RibbonGraphs.RibbonSurface.InteriorParameter.not_attached {k l : ℕ} {P : RibbonSurface k l}
    {p : P.CorePoint} (hp : P.InteriorParameter p) (q : Fin P.coupons) : ¬ P.AttachedAt p q := by
  obtain ⟨b | j,u⟩ := p
  · rintro ⟨e,_,_,eq,_⟩
    cases e
    · exact hp.1.ne' eq
    · exact hp.2.ne eq
  · exact id

private theorem exists_attached_of_not_interior (p : G.surface.CorePoint)
    (hz : (G.surface.location p).2 ∈ Ioo 0 1) (h : ¬ G.surface.InteriorParameter p) :
    ∃ q, G.surface.AttachedAt p q := by
  let P := G.surface
  obtain ⟨b | j,u⟩ := p
  · obtain ⟨e,he⟩ : ∃ e : Base, u.val = e.coordinate := by
      have hu : u.val ∈ Icc (0 : ℝ) 1 := u.property
      by_cases zero : u.val = 0
      · exact ⟨.bottom,zero⟩
      · exact ⟨.top,hu.2.eq_of_not_lt (fun lt ↦ h ⟨hu.1.lt_of_ne (Ne.symm zero),lt⟩)⟩
    have mem : P.coreCurve (.inl b) u ∈ (P.band b).base e :=
      ⟨1/2,by norm_num,congrArg (fun v ↦ (P.band b).param (1/2,v)) he.symm⟩
    rw [P.base_eq] at mem
    cases port : P.ends (b,e) with
    | input i => rw [port] at mem; exact (hz.1.ne' mem.2.2).elim
    | output i => rw [port] at mem; exact (hz.2.ne mem.2.2).elim
    | coupon q side i => exact ⟨q,e,side,i,he,port⟩
  · exact (h trivial).elim

private theorem disjoint_exterior (a b : ℝ) (side : Base) :
    Disjoint (side.select (Iio a) (Ioi b)) (Icc a b) := by
  apply disjoint_left.mpr
  cases side
  · exact fun _ hl h ↦ (not_lt_of_ge h.1) hl
  · exact fun _ hr h ↦ (not_lt_of_ge h.2) hr

/-- Follow either exterior context at any height of the closed coupon interval,
including through the levels where the attached bands end. -/
theorem IsGeneric.eventually_exists_coupon_exterior (hg : D.IsGeneric) (q : Fin G.surface.coupons)
    (side : Base) {u v : ℝ} (hu : u ∈ Icc (D.frame q).bottom (D.frame q).top)
    (hv : v ∈ Icc (D.frame q).bottom (D.frame q).top)
    (L : CutContext G u (side.select (Iio (D.frame q).left) (Ioi (D.frame q).right))) :
    ∀ᶠ w in 𝓝 v, ∃ M : CutContext G w (side.select (Iio (D.frame q).left) (Ioi (D.frame q).right)),
      M.colors = L.colors := by
  let P := G.surface
  let F := D.frame q
  let A := side.select (Iio F.left) (Ioi F.right)
  let J := Icc F.bottom F.top
  have disj : Disjoint A (Icc F.left F.right) := disjoint_exterior ..
  have near {z : ℝ} (hz : z ∈ J) (K : CutContext G z A) :
      ∀ᶠ w in 𝓝 z, ∃ M : CutContext G w A, M.colors = K.colors := by
    have gap (p : P.CorePoint) (hp : (P.location p).2 = z)
        (edge : (P.location p).1 = side.select F.left F.right) : False := by
      have hx : (P.location p).1 ∈ Icc F.left F.right := by
        rw [edge]; cases side <;> exact ⟨by first | rfl | exact F.width_pos.le,
          by first | rfl | exact F.width_pos.le⟩
      obtain ⟨e,i,rfl⟩ := D.exists_couponCorePoint_of_mem_rectangle q p ⟨hx,hp ▸ hz⟩
      have loc := (D.couponCorePoint_location q e i).1
      cases side
      · exact loc.1.ne' edge
      · exact loc.2.ne edge
    have inter (p : P.CorePoint) (hp : p ∈ K.points) : P.InteriorParameter p := by
      have ⟨hlev,hx⟩ := (K.complete p).mp hp
      have bounds := Event.bounds_in_open_slab (D := D) (.coupon q) trivial
      by_contra hn
      obtain ⟨r,hr⟩ := exists_attached_of_not_interior p
        (hlev ▸ And.intro (bounds.1.trans_le hz.1) (hz.2.trans_lt bounds.2)) hn
      have rect := (D.coupon_contacts p r).mpr hr
      have eq := hg.eq_of_height_mem (e := .coupon r) trivial (f := .coupon q) trivial rect.2 (hlev ▸ hz)
      cases eq
      exact disjoint_left.mp disj hx rect.1
    have stable (p : P.CorePoint) (hp : (P.location p).2 = z) := (K.complete p).trans
      (and_iff_right hp)
    cases side
    · exact K.eventually_exists_exterior .bottom inter gap stable
    · exact K.eventually_exists_exterior .top inter gap stable
  let cut (w : J) : CutContext G w.val A :=
    (hg.nonempty_cutContext_of_disjoint (e := .coupon q) trivial w.property disj).some
  let word (w : J) := (cut w).colors
  have constancy : IsLocallyConstant word := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro w
    filter_upwards [(continuous_subtype_val (p := fun y ↦ y ∈ J)).continuousAt.eventually
      (near w.property (cut w))] with y ⟨K,hK⟩
    exact (congrArg CutContext.colors (Subsingleton.elim (cut y) K)).trans hK
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have eq := constancy.apply_eq_of_preconnectedSpace (⟨v,hv⟩ : J) ⟨u,hu⟩
  have eqL := congrArg CutContext.colors (Subsingleton.elim (cut ⟨u,hu⟩) L)
  filter_upwards [near hv (cut ⟨v,hv⟩)] with w ⟨M,hM⟩
  exact ⟨M,hM.trans (eq.trans eqL)⟩

end Turaev94.RibbonGraphs.StandardProjection
