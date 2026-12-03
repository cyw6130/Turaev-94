/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.NormNum

/-!
# Smooth ribbon surfaces in the slab

Turaev I.2.1 uses oriented rectangles for bands and coupons and oriented cylinders for annuli.
A chart on a closed piece is written using a smooth extension in Euclidean coordinates. The
order of differentiability is the top of `ℕ∞`, denoted `∞` in Mathlib. The
annular chart is periodic in its first coordinate. The ordered coordinate tangents give the
surface orientation, independently of the direction of the core.

A presentation records each band end exactly once, either at the boundary or on a coupon base.
On each coupon base the attachment intervals are listed in increasing chart coordinate. The
oriented chart induces this order on the bottom base and its opposite induces it on the top.
Local regular level sets express smoothness across band-coupon seams, where checking each
piece separately would allow a crease. Boundary collars are products in ambient coordinates.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

/-- Coordinates in the right-handed ambient space, written as `(x, y, z)`. -/
abbrev Space := ℝ × ℝ × ℝ

/-- The domain of a rectangular piece and a fundamental domain for the cylindrical chart. -/
def unitSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The two bases of a parametrized rectangle. -/
inductive Base
  | bottom
  | top
  deriving DecidableEq

/-- Coordinate of a base in the model interval. -/
def Base.coordinate : Base → ℝ
  | .bottom => 0
  | .top => 1

/-- A smooth parametrization regular everywhere on its closed parameter square. -/
structure SmoothPatch where
  param : ℝ × ℝ → Space
  smooth : ContDiff ℝ (⊤ : ℕ∞) param
  immersion : ∀ p ∈ unitSquare, Function.Injective (fderiv ℝ param p)

namespace SmoothPatch

/-- The compact subset occupied by a parametrized piece. -/
def support (P : SmoothPatch) : Set Space := P.param '' unitSquare

theorem isCompact_support (P : SmoothPatch) : IsCompact P.support :=
  (isCompact_Icc.prod isCompact_Icc).image P.smooth.continuous

/-- The ambient arc obtained by restricting the chart to a base. -/
def base (P : SmoothPatch) (e : Base) : Set Space :=
  (fun x ↦ P.param (x, e.coordinate)) '' Icc 0 1

theorem base_subset_support (P : SmoothPatch) (e : Base) : P.base e ⊆ P.support := by
  rintro p ⟨s, hs, rfl⟩
  exact ⟨(s,e.coordinate), ⟨hs, by cases e <;> norm_num [Base.coordinate]⟩, rfl⟩

end SmoothPatch

/-- An oriented embedded rectangle. The chart transports the orientation of the square. -/
structure Rectangle extends SmoothPatch where
  embedding : InjOn param unitSquare

/-- Injectivity of the rectangular chart makes its two bases disjoint. -/
theorem Rectangle.base_eq_of_mem {P : Rectangle} {e d : Base} {p : Space}
    (he : p ∈ P.base e) (hd : p ∈ P.base d) : e = d := by
  obtain ⟨x, hx, rfl⟩ := he
  obtain ⟨y, hy, h⟩ := hd
  have he' : (x, e.coordinate) ∈ unitSquare :=
    ⟨hx, by cases e <;> norm_num [Base.coordinate]⟩
  have hd' : (y, d.coordinate) ∈ unitSquare :=
    ⟨hy, by cases d <;> norm_num [Base.coordinate]⟩
  have h' := congrArg Prod.snd (P.embedding hd' he' h)
  cases e <;> cases d <;> first | rfl | norm_num [Base.coordinate] at h'

/-- A directed band. The direction points away from the indicated base along the core. -/
structure Band extends Rectangle where
  start : Base

/-- The interval through the middle of a band. -/
noncomputable def Band.core (B : Band) : Set Space := (fun t ↦ B.param (1 / 2, t)) '' Icc 0 1

/-- An oriented coupon with its distinguished base at parameter height zero. -/
structure Coupon extends Rectangle

/-- A directed annulus in periodic angle coordinates (one turn has length one).
The two-to-one overlap at the angular cut is exactly the periodic identification. -/
structure Annulus extends SmoothPatch where
  periodic : ∀ t ∈ Icc (0 : ℝ) 1, Function.Periodic (fun s ↦ param (s, t)) 1
  embedding : InjOn param (Ico 0 1 ×ˢ Icc 0 1)
  increasing : Bool

/-- The circle of radial coordinate `1/2` in a directed annulus. -/
noncomputable def Annulus.core (A : Annulus) : Set Space := (fun s ↦ A.param (s, 1 / 2)) '' Icc 0 1

/-- A nondegenerate closed attachment interval strictly inside a coupon base (I.2.1). -/
structure AttachmentInterval where
  left : ℝ
  right : ℝ
  left_pos : 0 < left
  lt : left < right
  right_lt_one : right < 1

/-- The standard boundary interval of I.2.1 at arbitrary height.
The index `i.val = 0` gives the first interval, centered at `1`. -/
def standardInterval {n : ℕ} (i : Fin n) (z : ℝ) : Set Space :=
  {p | p.1 ∈ Icc ((i.val : ℝ) + 1 - 1 / 10) ((i.val : ℝ) + 1 + 1 / 10) ∧
    p.2.1 = 0 ∧ p.2.2 = z}

/-- The boundary slots and the ordered slots on the two bases of each coupon. -/
inductive Port (k l c : ℕ) (arity : Fin c → Base → ℕ)
  | input (i : Fin k)
  | output (j : Fin l)
  | coupon (q : Fin c) (e : Base) (i : Fin (arity q e))

/-- Finite parametrized pieces of a ribbon surface, prior to imposing their incidences. -/
structure RibbonPieces where
  bands : ℕ
  annuli : ℕ
  coupons : ℕ
  band : Fin bands → Band
  annulus : Fin annuli → Annulus
  coupon : Fin coupons → Coupon

namespace RibbonPieces

/-- The union of the images of every piece. -/
def support (P : RibbonPieces) : Set Space :=
  (⋃ b, (P.band b).support) ∪ (⋃ a, (P.annulus a).support) ∪ (⋃ q, (P.coupon q).support)

theorem isCompact_support (P : RibbonPieces) : IsCompact P.support :=
  ((isCompact_iUnion fun b ↦ (P.band b).isCompact_support).union
    (isCompact_iUnion fun a ↦ (P.annulus a).isCompact_support)).union
    (isCompact_iUnion fun q ↦ (P.coupon q).isCompact_support)

end RibbonPieces

/-- Determinant of three ambient tangent vectors in the right-handed coordinate system. -/
def orientedVolume (a b c : Space) : ℝ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
    a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) + a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- A transverse field represents the orientation transported by the chart. -/
def SmoothPatch.positivelyOriented (P : SmoothPatch) (v : Space → Space) : Prop :=
  ∀ p ∈ unitSquare,
    0 < orientedVolume (fderiv ℝ P.param p (1, 0)) (fderiv ℝ P.param p (0, 1)) (v (P.param p))

/-- A numbered presentation of an uncolored smooth ribbon `(k,l)`-graph, with the
orientations of the surface and of its cores as in I.2.1 and the collars of ruling A1. -/
structure RibbonSurface (k l : ℕ) extends RibbonPieces where
  arity : Fin coupons → Base → ℕ
  ends : Fin bands × Base ≃ Port k l coupons arity
  interval : (q : Fin coupons) → (e : Base) → Fin (arity q e) → AttachmentInterval
  ordered : ∀ q e i j, i < j → (interval q e i).right < (interval q e j).left
  base_eq : ∀ b e, (band b).base e =
    match ends (b, e) with
    | .input i => standardInterval i 0
    | .output j => standardInterval j 1
    | .coupon q side i =>
      (fun s ↦ (coupon q).param (s, side.coordinate)) ''
        Icc (interval q side i).left (interval q side i).right
  disjoint_bands : Pairwise (fun i j ↦ Disjoint (band i).support (band j).support)
  disjoint_annuli : Pairwise (fun i j ↦ Disjoint (annulus i).support (annulus j).support)
  disjoint_coupons : Pairwise (fun i j ↦ Disjoint (coupon i).support (coupon j).support)
  band_annulus : ∀ b a, Disjoint (band b).support (annulus a).support
  coupon_annulus : ∀ q a, Disjoint (coupon q).support (annulus a).support
  band_coupon : ∀ b q p, p ∈ (band b).support ∩ (coupon q).support ↔
    ∃ e side i, ends (b, e) = .coupon q side i ∧ p ∈ (band b).base e
  in_slab : ∀ p ∈ toRibbonPieces.support, p.2.2 ∈ Icc (0 : ℝ) 1
  smooth_seams : ∀ p ∈ toRibbonPieces.support,
    ∃ (U : Set Space) (g : Space → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ toRibbonPieces.support, g x = 0
  orientation : ∃ v : Space → Space, ContinuousOn v toRibbonPieces.support ∧
    (∀ b, (band b).positivelyOriented v) ∧ (∀ a, (annulus a).positivelyOriented v) ∧
    (∀ q, (coupon q).positivelyOriented v) ∧
    ∀ p ∈ toRibbonPieces.support, p.2.2 = 0 ∨ p.2.2 = 1 →
      0 < orientedVolume (1, 0, 0) (0, 0, 1) (v p)
  collars : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
    (∀ p : Space, p.2.2 ∈ Icc 0 δ →
      (p ∈ toRibbonPieces.support ↔ ∃ i : Fin k, p ∈ standardInterval i p.2.2)) ∧
    ∀ p : Space, p.2.2 ∈ Icc (1 - δ) 1 →
      (p ∈ toRibbonPieces.support ↔ ∃ j : Fin l, p ∈ standardInterval j p.2.2)

namespace RibbonSurface

/-- A ribbon graph is compact, including the empty graph. -/
theorem isCompact (G : RibbonSurface k l) : IsCompact G.support := G.isCompact_support

/-- The lower horizontal section is exactly the prescribed disjoint intervals. -/
theorem mem_bottom_iff (G : RibbonSurface k l) (x y : ℝ) :
    (x, y, 0) ∈ G.support ↔ ∃ i : Fin k, (x, y, 0) ∈ standardInterval i 0 := by
  obtain ⟨δ, hδ, _, h, _⟩ := G.collars
  exact h (x, y, 0) ⟨le_rfl, hδ.le⟩

/-- The upper horizontal section is exactly the prescribed disjoint intervals. -/
theorem mem_top_iff (G : RibbonSurface k l) (x y : ℝ) :
    (x, y, 1) ∈ G.support ↔ ∃ j : Fin l, (x, y, 1) ∈ standardInterval j 1 := by
  obtain ⟨δ, hδ, _, _, h⟩ := G.collars
  exact h (x, y, 1) ⟨sub_le_self 1 hδ.le, le_rfl⟩

/-- Every point of the surface in a boundary plane belongs to a free band base. -/
theorem exists_free_base (G : RibbonSurface k l) {p : Space} (hp : p ∈ G.support)
    (hz : p.2.2 = 0 ∨ p.2.2 = 1) :
    ∃ b e, p ∈ (G.band b).base e ∧
      ((∃ i, G.ends (b,e) = .input i) ∨ ∃ j, G.ends (b,e) = .output j) := by
  obtain ⟨x, y, z⟩ := p
  obtain rfl | rfl := hz
  · obtain ⟨i, hi⟩ := (G.mem_bottom_iff x y).1 hp
    generalize h : G.ends.symm (.input i) = a
    obtain ⟨b,e⟩ := a
    have h' : G.ends (b,e) = .input i := by rw [← h, Equiv.apply_symm_apply]
    exact ⟨b, e, by simpa only [G.base_eq, h'] using hi, Or.inl ⟨i,h'⟩⟩
  · obtain ⟨j, hj⟩ := (G.mem_top_iff x y).1 hp
    generalize h : G.ends.symm (.output j) = a
    obtain ⟨b,e⟩ := a
    have h' : G.ends (b,e) = .output j := by rw [← h, Equiv.apply_symm_apply]
    exact ⟨b, e, by simpa only [G.base_eq, h'] using hj, Or.inr ⟨j,h'⟩⟩

/-- Every annulus lies in the interior of the slab. -/
theorem annulus_interior (G : RibbonSurface k l) (a : Fin G.annuli)
    {p : Space} (hp : p ∈ (G.annulus a).support) : p.2.2 ∈ Ioo 0 1 := by
  have hs : p ∈ G.support := Or.inl (Or.inr (mem_iUnion.mpr ⟨a,hp⟩))
  have hz : ¬ (p.2.2 = 0 ∨ p.2.2 = 1) := by
    intro h
    obtain ⟨b,e,he,_⟩ := G.exists_free_base hs h
    exact Set.disjoint_left.mp (G.band_annulus b a) ((G.band b).base_subset_support e he) hp
  exact ⟨lt_of_le_of_ne (G.in_slab p hs).1 (fun h ↦ hz (.inl h.symm)),
    lt_of_le_of_ne (G.in_slab p hs).2 (fun h ↦ hz (.inr h))⟩

/-- Every coupon, including both its bases, lies in the interior of the slab. -/
theorem coupon_interior (G : RibbonSurface k l) (q : Fin G.coupons)
    {p : Space} (hp : p ∈ (G.coupon q).support) : p.2.2 ∈ Ioo 0 1 := by
  have hs : p ∈ G.support := Or.inr (mem_iUnion.mpr ⟨q,hp⟩)
  have hz : ¬ (p.2.2 = 0 ∨ p.2.2 = 1) := by
    intro h
    obtain ⟨b,e,he,free⟩ := G.exists_free_base hs h
    obtain ⟨d, side, i, attached, hd⟩ := (G.band_coupon b q p).1
      ⟨(G.band b).base_subset_support e he, hp⟩
    have hde := (G.band b).base_eq_of_mem hd he
    subst d
    obtain ⟨j,h⟩ | ⟨j,h⟩ := free <;> rw [h] at attached <;> cases attached
  exact ⟨lt_of_le_of_ne (G.in_slab p hs).1 (fun h ↦ hz (.inl h.symm)),
    lt_of_le_of_ne (G.in_slab p hs).2 (fun h ↦ hz (.inr h))⟩

end RibbonSurface

end Turaev94.RibbonGraphs
