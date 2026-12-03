/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlFibers
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Standard projection of the signed curl

The two crossings use the same picture with reversed depth. The whole band has
positive picture Jacobian. The overpass and underpass have horizontal tangents
of opposite signs and positive vertical velocities.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl

open Set Filter CategoryTheory StandardProjection
open scoped ContDiff Topology

noncomputable section

def turns : CrossingSign → ℤ
  | .pos => 1
  | .neg => -1

/-- A radius simultaneously admitting the three prescribed singular levels and
positive blackboard framing on the entire band. -/
structure Drawing (sign : CrossingSign) where
  radius : ℝ
  levels : Levels radius
  blackboard : (band (turns sign) radius .top).IsBlackboard

theorem nonempty_drawing (sign : CrossingSign) : Nonempty (Drawing sign) := by
  obtain ⟨b,hb⟩ := exists_radius_bound (turns sign)
  obtain ⟨R,h,hR,⟨P⟩⟩ := exists_profile b
  obtain ⟨L⟩ := P.nonempty_levels hR
  exact ⟨⟨R,L,isBlackboard_band .top (hb R h.le)⟩⟩

namespace Drawing

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {sign : CrossingSign} (D : Drawing sign) (V : C)

def tangle := coloredTangle (turns sign) D.radius (.down V) D.blackboard

def point (x : ℝ) (hx : x ∈ Icc 0 1) : (D.tangle V).val.surface.CorePoint := ⟨.inl (0 : Fin 1),x,hx⟩

variable {V} in
theorem point_eta (p : (D.tangle V).val.surface.CorePoint) :
    ∃ (x : ℝ) (hx : x ∈ Icc 0 1), p = D.point V x hx := by
  obtain ⟨i|e,x⟩ := p
  · exact ⟨x,x.property,by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl⟩
  · exact e.elim0

variable {V} in
theorem point_inj {x y : ℝ} {hx hy} :
    D.point V x hx = D.point V y hy ↔ x = y :=
  ⟨congrArg (fun p : (D.tangle V).val.surface.CorePoint ↦ p.2.val),fun e ↦ by subst y; rfl⟩

theorem projectedCore (x : ℝ) :
    (D.tangle V).val.surface.projectedCore (.inl (0 : Fin 1)) x = (coreX D.radius x,coreZ D.radius x) := by
  change picture (param (turns sign) D.radius (1/2,x)) = _
  cases sign <;> simp only [turns,param_core_pos,param_core_neg,picture]

theorem location (x : ℝ) (hx) : (D.tangle V).val.surface.location (D.point V x hx) =
    (coreX D.radius x,coreZ D.radius x) := D.projectedCore V x

theorem depth (x : ℝ) (hx) : (D.tangle V).val.surface.depthCoord (D.point V x hx) =
    match sign with
    | .pos => D.radius*Twist.sine 1 x
    | .neg => -(D.radius*Twist.sine 1 x) := by
  change (param (turns sign) D.radius (1/2,x)).2.1 = _
  cases sign <;> simp only [turns,param_core_pos,param_core_neg]

theorem tangent (x : ℝ) (hx) : (D.tangle V).val.surface.tangent (D.point V x hx) =
    (deriv (coreX D.radius) x,deriv (coreZ D.radius) x) := by
  change deriv ((D.tangle V).val.surface.projectedCore (.inl (0 : Fin 1))) x = _
  rw [funext (D.projectedCore V)]
  exact ((hasDerivAt_coreX D.radius x).deriv ▸ (hasDerivAt_coreX D.radius x)).prodMk
    (((smooth_coreZ D.radius).differentiable (by decide) x).hasDerivAt) |>.deriv

theorem heightFunction : (D.tangle V).val.surface.heightFunction (.inl (0 : Fin 1)) = coreZ D.radius :=
  funext fun x ↦ congrArg Prod.snd (D.projectedCore V x)

theorem reflect_dom {t : ℝ} (ht : t ∈ Icc 0 1) : 1-t ∈ Icc 0 1 :=
  ⟨by linarith [ht.2],by linarith [ht.1]⟩

def early := D.point V D.levels.cross D.levels.cross_dom
def late := D.point V (1-D.levels.cross) (reflect_dom D.levels.cross_dom)
def high := D.point V D.levels.peak D.levels.peak_dom
def low := D.point V (1-D.levels.peak) (reflect_dom D.levels.peak_dom)

def over := match sign with | .pos => D.late V | .neg => D.early V
def under := match sign with | .pos => D.early V | .neg => D.late V

theorem coincident {p q : (D.tangle V).val.surface.CorePoint} (hne : p ≠ q)
    (h : (D.tangle V).val.surface.location p = (D.tangle V).val.surface.location q) :
    (p = D.early V ∧ q = D.late V) ∨ (p = D.late V ∧ q = D.early V) := by
  obtain ⟨x,hx,rfl⟩ := D.point_eta p
  obtain ⟨y,hy,rfl⟩ := D.point_eta q
  rw [location,location,Prod.mk.injEq] at h
  rcases lt_or_gt_of_ne (fun e ↦ hne ((D.point_inj).mpr e)) with h'|h'
  · obtain ⟨e,e'⟩ := D.levels.coincidence hx hy h' h.1 h.2
    exact .inl ⟨D.point_inj.mpr e,D.point_inj.mpr e'⟩
  · obtain ⟨e,e'⟩ := D.levels.coincidence hy hx h' h.1.symm h.2.symm
    exact .inr ⟨D.point_inj.mpr e',D.point_inj.mpr e⟩

theorem early_late_location : (D.tangle V).val.surface.location (D.early V) =
    (D.tangle V).val.surface.location (D.late V) := by
  simp [early,late,location,coreX_reflect,coreZ_reflect _ D.levels.cross_dom,D.levels.cross_height]
  norm_num

theorem cross_mem : D.levels.cross ∈ Ioo (1/4) (1/2) :=
  ⟨D.levels.cross_mem.1,D.levels.cross_mem.2.trans D.levels.peak_mem.2⟩

theorem crossing_occurs : (D.tangle V).val.surface.Overcrossing (D.over V) (D.under V) := by
  have hs := mul_pos D.levels.radius_pos (sine_one_pos D.cross_mem)
  cases sign
  · refine ⟨(D.early_late_location V).symm,?_⟩
    simp only [over,under,early,late,depth,sine_one_reflect,mul_neg]
    linarith
  · refine ⟨D.early_late_location V,?_⟩
    simp only [over,under,early,late,depth,sine_one_reflect,mul_neg,neg_neg]
    linarith

theorem crossing_iff (p q : (D.tangle V).val.surface.CorePoint) :
    (D.tangle V).val.surface.Overcrossing p q ↔ p = D.over V ∧ q = D.under V := by
  constructor
  · intro h
    have hne : p ≠ q := by rintro rfl; exact (lt_irrefl _ h.2)
    have h' := (D.crossing_occurs V).2
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ := D.coincident V hne h.1 <;> cases sign <;>
      first | exact ⟨rfl,rfl⟩ | exact (h.2.asymm h').elim
  · rintro ⟨rfl,rfl⟩
    exact D.crossing_occurs V

theorem critical {x : ℝ} (hx : x ∈ Icc 0 1) (h : deriv (coreZ D.radius) x = 0) :
    x = D.levels.peak ∨ x = 1-D.levels.peak := by
  rcases lt_trichotomy x D.levels.peak with h₁|e|h₁
  · exact ((D.levels.bottom_pos _ ⟨hx.1,h₁⟩).ne' h).elim
  · exact .inl e
  rcases lt_trichotomy x (1-D.levels.peak) with h₂|e|h₂
  · exact ((D.levels.middle_neg _ ⟨h₁,h₂⟩).ne h).elim
  · exact .inr e
  · exact ((D.levels.top_pos _ ⟨h₂,hx.2⟩).ne' h).elim

theorem early_velocity :
    ((D.tangle V).val.surface.tangent (D.early V)).1 < 0 ∧
    0 < ((D.tangle V).val.surface.tangent (D.early V)).2 := by
  rw [early,tangent]
  exact ⟨deriv_coreX_neg D.levels.radius_pos D.cross_mem,
    D.levels.bottom_pos _ ⟨D.levels.cross_dom.1,D.levels.cross_mem.2⟩⟩

theorem late_velocity :
    0 < ((D.tangle V).val.surface.tangent (D.late V)).1 ∧
    0 < ((D.tangle V).val.surface.tangent (D.late V)).2 := by
  rw [late,tangent,deriv_coreX_reflect]
  exact ⟨neg_pos.mpr (deriv_coreX_neg D.levels.radius_pos D.cross_mem),
    D.levels.top_pos _ ⟨by linarith [D.levels.cross_mem.2],(reflect_dom D.levels.cross_dom).2⟩⟩

/-- The one-band drawing is a standard projection with the overpass given by the twist sign. -/
def projection : StandardProjection (D.tangle V).val where
  frame q := q.elim0
  flat q := q.elim0
  disjoint_frames q := q.elim0
  band_blackboard _ := D.blackboard
  annulus_blackboard q := q.elim0
  coupon_blackboard q := q.elim0
  regular p := by
    obtain ⟨x,hx,rfl⟩ := D.point_eta p
    rw [tangent]
    intro h
    have hx' := congrArg Prod.fst h
    have hz' := congrArg Prod.snd h
    obtain rfl|e := D.critical hx hz'
    · exact (deriv_coreX_neg D.levels.radius_pos D.levels.peak_mem).ne hx'
    · rw [e,deriv_coreX_reflect] at hx'
      exact (neg_pos.mpr (deriv_coreX_neg D.levels.radius_pos D.levels.peak_mem)).ne' hx'
  separated_depth p q h e := by
    have hd := (D.crossing_occurs V).2.ne
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ := D.coincident V h e <;> cases sign <;> first | exact hd | exact hd.symm
  double_points p q r h e := by
    by_cases hr : r = p
    · exact .inl hr
    by_cases hq : r = q
    · exact .inr hq
    obtain ⟨rfl,rfl⟩ := (D.crossing_iff V p q).mp h
    rcases D.coincident V hr e with ⟨hr',_⟩|⟨hr',_⟩ <;> cases sign <;>
      first | exact (hr hr').elim | exact (hq hr').elim
  transverse p q h := by
    obtain ⟨rfl,rfl⟩ := (D.crossing_iff V p q).mp h
    obtain ⟨he,hz⟩ := D.early_velocity V
    obtain ⟨hl,hw⟩ := D.late_velocity V
    cases sign
    · exact (sub_pos.mpr ((mul_neg_of_pos_of_neg hw he).trans (mul_pos hl hz))).ne'
    · exact (sub_neg.mpr ((mul_neg_of_neg_of_pos he hw).trans (mul_pos hz hl))).ne
  interior_crossings p q h := by
    obtain ⟨rfl,rfl⟩ := (D.crossing_iff V p q).mp h
    have he : D.levels.cross ∈ Ioo 0 1 := ⟨by linarith [D.cross_mem.1],by linarith [D.cross_mem.2]⟩
    have hl : 1-D.levels.cross ∈ Ioo 0 1 := ⟨by linarith [he.2],by linarith [he.1]⟩
    cases sign
    · exact ⟨hl,he⟩
    · exact ⟨he,hl⟩
  coupon_contacts _ q := q.elim0

theorem peak_max : IsLocalMax (coreZ D.radius) D.levels.peak :=
  isLocalMax_of_deriv_deriv_neg D.levels.peak_second D.levels.peak_zero (smooth_coreZ D.radius).continuous.continuousAt

theorem valley_min : IsLocalMin (coreZ D.radius) (1-D.levels.peak) :=
  isLocalMin_of_deriv_deriv_pos D.levels.valley_second D.levels.valley_zero (smooth_coreZ D.radius).continuous.continuousAt

private theorem second_zero {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMin f x) (k : IsLocalMax f x) :
    deriv (deriv f) x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ ↦ f x) := by filter_upwards [h,k] with y hy hy' using hy'.antisymm hy
  simpa using he.deriv.deriv_eq

theorem minimum_iff (p : (D.tangle V).val.surface.CorePoint) : (Event.minimum p).Occurs ↔ p = D.low V := by
  obtain ⟨x,hx,rfl⟩ := D.point_eta p
  change (x ∈ Ioo 0 1 ∧ IsLocalMin ((D.tangle V).val.surface.heightFunction (.inl (0 : Fin 1))) x) ↔ _
  rw [heightFunction]
  constructor
  · intro h
    rcases D.critical hx h.2.deriv_eq_zero with e|e
    · exact (D.levels.peak_second.ne (second_zero (e ▸ h.2) D.peak_max)).elim
    · exact D.point_inj.mpr e
  · intro h
    have e := D.point_inj.mp h
    obtain rfl := e
    exact ⟨⟨by linarith [D.levels.peak_mem.2],by linarith [D.levels.peak_mem.1]⟩,D.valley_min⟩

theorem maximum_iff (p : (D.tangle V).val.surface.CorePoint) : (Event.maximum p).Occurs ↔ p = D.high V := by
  obtain ⟨x,hx,rfl⟩ := D.point_eta p
  change (x ∈ Ioo 0 1 ∧ IsLocalMax ((D.tangle V).val.surface.heightFunction (.inl (0 : Fin 1))) x) ↔ _
  rw [heightFunction]
  constructor
  · intro h
    rcases D.critical hx h.2.deriv_eq_zero with e|e
    · exact D.point_inj.mpr e
    · exact (D.levels.valley_second.ne' (second_zero D.valley_min (e ▸ h.2))).elim
  · intro h
    have e := D.point_inj.mp h
    obtain rfl := e
    exact ⟨⟨by linarith [D.levels.peak_mem.1],by linarith [D.levels.peak_mem.2]⟩,D.peak_max⟩

end Drawing

end

end Turaev94.RibbonGraphs.Curl
