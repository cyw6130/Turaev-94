/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.Moves

/-!
# The generalized Fenn–Rourke 1-move

In Figure II.3.1 a vertical bunch of strands undergoes one right-hand turn
and acquires a positively framed circle surrounding the bunch. The circle
is tilted slightly so that its projection to the picture plane is an ellipse.
Both diagrams in the local comparison have regular projections.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Polar coordinates and the angular profile for one right-hand turn in a cylinder. -/
structure TwistCylinder where
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  bottom : ℝ
  top : ℝ
  height_pos : bottom < top
  angle : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) angle
  monotone : Monotone angle
  below : ∀ z ≤ bottom, angle z = 0
  above : ∀ z ≥ top, angle z = 2 * Real.pi

namespace TwistCylinder

/-- Horizontal displacement from the central axis. -/
def displacement (U : TwistCylinder) (p : Space) : ℂ := ⟨p.1,p.2.1⟩ - U.center

/-- The replacement window includes a collar outside the encircling component. -/
def window (U : TwistCylinder) : Set Space :=
  {p | ‖U.displacement p‖ ≤ 2 * U.radius ∧ p.2.2 ∈ Icc U.bottom U.top}

/-- Rotation is counterclockwise as seen from above the positively oriented z-axis. -/
noncomputable def rotate (U : TwistCylinder) (p : Space) : Space :=
  let w := U.center + circleMap 0 1 (U.angle p.2.2) * U.displacement p
  (w.re,w.im,p.2.2)

/-- Correspondence on the pieces cut by the cylinder; outside the window the pieces agree. -/
def replaces (U : TwistCylinder) (p q : Space) : Prop :=
  (p ∈ U.window → q = U.rotate p) ∧ (p ∉ U.window → q = p)

/-- A gently tilted planar ellipse encircling the axis halfway up the cylinder. -/
noncomputable def meridian (U : TwistCylinder) (t : ℝ) : Space :=
  let w := circleMap U.center U.radius t
  (w.re,w.im,(U.bottom + U.top) / 2 + ((U.top - U.bottom) / 4) * Real.sin t)

/-- Turning a strand keeps its distance from the central axis. -/
theorem norm_displacement_rotate (U : TwistCylinder) (p : Space) :
    ‖U.displacement (U.rotate p)‖ = ‖U.displacement p‖ := by
  change ‖(U.center + circleMap 0 1 (U.angle p.2.2) * U.displacement p) - U.center‖ = _
  rw [add_sub_cancel_left, norm_mul, norm_circleMap_zero, abs_one, one_mul]

/-- The meridian stays strictly outside the radius of every twisted strand. -/
theorem meridian_ne_rotate (U : TwistCylinder) (t : ℝ) (p : Space)
    (hp : ‖U.displacement p‖ < U.radius) : U.meridian t ≠ U.rotate p := by
  have hm : ‖U.displacement (U.meridian t)‖ = U.radius := by
    change ‖circleMap U.center U.radius t - U.center‖ = U.radius
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos U.radius_pos]
  intro h
  rw [h, U.norm_displacement_rotate] at hm
  exact hp.ne hm

/-- The meridian lies in the interior of the vertical interval of the replacement. -/
theorem meridian_height (U : TwistCylinder) (t : ℝ) :
    (U.meridian t).2.2 ∈ Ioo U.bottom U.top := by
  change U.bottom < (U.bottom + U.top) / 2 + (U.top - U.bottom) / 4 * Real.sin t ∧
    (U.bottom + U.top) / 2 + (U.top - U.bottom) / 4 * Real.sin t < U.top
  have h : 0 < U.top - U.bottom := sub_pos.mpr U.height_pos
  constructor
  · nlinarith [mul_nonneg h.le ((show 0 ≤ Real.sin t + 1 by linarith [Real.neg_one_le_sin t]))]
  · nlinarith [mul_nonneg h.le (sub_nonneg.mpr (Real.sin_le_one t))]

end TwistCylinder

/-- Transport of a parameterized colored graph by a pointwise local replacement.
The matching fixes directions, incidence colors and each actual coupon morphism. -/
structure ColoredReplacement (R : Space → Space → Prop) (G H : ColoredRibbonSurface C [] []) where
  bands : Fin G.surface.bands ≃ Fin H.surface.bands
  annuli : Fin G.surface.annuli ≃ Fin H.surface.annuli
  coupons : Fin G.surface.coupons ≃ Fin H.surface.coupons
  band_patch : ∀ b p, p ∈ unitSquare →
    R ((G.surface.band b).param p) ((H.surface.band (bands b)).param p)
  band_direction : ∀ b, (G.surface.band b).start = (H.surface.band (bands b)).start
  band_color : ∀ b, G.bandColor b = H.bandColor (bands b)
  annulus_patch : ∀ a p, p ∈ unitSquare →
    R ((G.surface.annulus a).param p) ((H.surface.annulus (annuli a)).param p)
  annulus_direction : ∀ a, (G.surface.annulus a).increasing =
    (H.surface.annulus (annuli a)).increasing
  annulus_color : ∀ a, G.annulusColor a = H.annulusColor (annuli a)
  coupon_patch : ∀ q p, p ∈ unitSquare →
    R ((G.surface.coupon q).param p) ((H.surface.coupon (coupons q)).param p)
  coupon_boundary : ∀ q e, G.surface.couponBoundary G.bandColor q e =
    H.surface.couponBoundary H.bandColor (coupons q) e
  coupon_color : ∀ q, HEq (G.couponColor q) (H.couponColor (coupons q))

/-- A nondegenerate horizontal cross section of an untwisted vertical ribbon. -/
structure StrandInterval where
  left : ℝ
  right : ℝ
  ordered : left < right
  depthCoordinate : ℝ

/-- Horizontal points of the cross section, in the ambient x,y coordinates. -/
def StrandInterval.crossSection (J : StrandInterval) : Set ℂ :=
  {w | w.re ∈ Icc J.left J.right ∧ w.im = J.depthCoordinate}

/-- A diagram in the right-hand position of Figure II.3.1. Curves and surface strips
occupy precisely their vertical products in the window. No coupon meets the window. -/
structure VerticalStrands {m : ℕ} (P : SurgeryPair C m) (U : TwistCylinder) where
  linkStrands : ℕ
  graphStrands : ℕ
  position : Fin linkStrands → ℂ
  position_injective : Function.Injective position
  strip : Fin graphStrands → StrandInterval
  disjoint_strips : Pairwise (fun i j ↦ Disjoint (strip i).crossSection (strip j).crossSection)
  link_inside : ∀ i, dist (position i) U.center < U.radius
  graph_inside : ∀ j w, w ∈ (strip j).crossSection → dist w U.center < U.radius
  link_section : ∀ p ∈ U.window, p ∈ range P.link.lifted ↔ ∃ i, (⟨p.1,p.2.1⟩ : ℂ) = position i
  graph_section : ∀ p ∈ U.window, p ∈ P.graph.surface.support ↔
    ∃ j, (⟨p.1,p.2.1⟩ : ℂ) ∈ (strip j).crossSection
  no_coupons : ∀ q, Disjoint (P.graph.surface.coupon q).support U.window

/-- The insertion direction of a generalized Kirby 1-move (Turaev II.3.1, Figure 3.1).
The change in the absolute longitude uses the square of the algebraic number of strands
of that component through the spanning disk. -/
structure FennRourkeInsertion {m : ℕ} (P : SurgeryPair C m) (Q : SurgeryPair C (m + 1)) where
  cylinder : TwistCylinder
  strands : VerticalStrands P cylinder
  components : Fin (m + 1) ≃ Fin (m + 1)
  meridian : ∀ t, Q.link.lifted (components 0,t) = cylinder.meridian t
  meridian_framing : Q.link.framing (components 0) = 1
  link_pieces : ∀ (a : LinkParameter m),
    cylinder.replaces (P.link.lifted a) (Q.link.lifted (components a.1.succ,a.2))
  framings : ∀ i, Q.link.framing (components i.succ) = P.link.framing i +
    (Q.link.linkingMatrix (components 0) (components i.succ)) ^ 2
  graph_pieces : ColoredReplacement cylinder.replaces P.graph Q.graph

end Turaev94.KirbyCalculus
