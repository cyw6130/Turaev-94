/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Elementary
public import Turaev94.RibbonGraphs.Isotopy
public import Turaev94.RibbonGraphs.DiagramRelations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Projecting a smooth ribbon graph in standard position

Turaev I.2.1 projects onto the oriented picture plane in coordinates `(x,z)`.
The overpass has smaller ambient `y`. A standard-position presentation has
blackboard framing, recorded here by the positive Jacobian of each projected
surface chart, and flat horizontal-based coupons. The projected cores of bands
and annuli meet in transverse double points. Genericity in I.3.1 separates
crossings and nondegenerate height extrema. A horizontal slicing also isolates
each coupon and uses regular cuts, as in I.4.3.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory TauCeti
open scoped ContDiff

noncomputable section

/-- Projection to the oriented plane of Turaev's pictures. -/
def picture (x : Space) : ℝ × ℝ := (x.1,x.2.2)

/-- Signed area of two tangent vectors in the picture plane. -/
def pictureArea (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Blackboard framing of an oriented surface chart. Projection is an
orientation-preserving local immersion throughout the chart. -/
def SmoothPatch.IsBlackboard (P : SmoothPatch) : Prop :=
  ∀ p ∈ unitSquare, 0 < pictureArea (picture (fderiv ℝ P.param p (1, 0)))
    (picture (fderiv ℝ P.param p (0, 1)))

/-- A nondegenerate flat coupon parallel to the picture plane, with lower and upper base. -/
structure CouponFrame where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  depth : ℝ
  width_pos : left < right
  height_pos : bottom < top

def CouponFrame.rectangle (F : CouponFrame) : Set (ℝ × ℝ) :=
  Icc F.left F.right ×ˢ Icc F.bottom F.top

def CouponFrame.baseHeight (F : CouponFrame) : Base → ℝ
  | .bottom => F.bottom
  | .top => F.top

/-- The frame describes the actual embedded coupon and both distinguished sides. -/
def CouponFrame.Realizes (F : CouponFrame) (P : Coupon) : Prop :=
  P.support = {p | picture p ∈ F.rectangle ∧ p.2.1 = F.depth} ∧
    ∀ e, P.base e = {p | p.1 ∈ Icc F.left F.right ∧ p.2.1 = F.depth ∧ p.2.2 = F.baseHeight e}

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

/-- The directed pieces that carry projected core curves. -/
abbrev Strand := Fin G.bands ⊕ Fin G.annuli

def coreCurve : G.Strand → ℝ → Space
  | .inl b, t => (G.band b).param (1/2, t)
  | .inr a, t => (G.annulus a).param (t, 1/2)

/-- The annular fundamental interval includes the seam exactly once. -/
def coreDomain : G.Strand → Set ℝ
  | .inl _ => Icc 0 1
  | .inr _ => Ico 0 1

/-- A distinct parameter on the disjoint union of the projected cores. -/
abbrev CorePoint := (r : G.Strand) × {t : ℝ // t ∈ G.coreDomain r}

def projectedCore (r : G.Strand) := picture ∘ G.coreCurve r
def location (p : G.CorePoint) := G.projectedCore p.1 p.2
def depthCoord (p : G.CorePoint) := (G.coreCurve p.1 p.2).2.1
def tangent (p : G.CorePoint) := deriv (G.projectedCore p.1) p.2.val

def direction : G.Strand → ℝ
  | .inl b => if (G.band b).start = .bottom then 1 else -1
  | .inr a => if (G.annulus a).increasing then 1 else -1

/-- Annular extrema can occur at the angular seam. Rectangular endpoints lie on free intervals or coupon bases. -/
def InteriorParameter (p : G.CorePoint) : Prop :=
  match p.1 with | .inl _ => p.2.val ∈ Ioo 0 1 | .inr _ => True

/-- A projected coincidence, labelled over then under. -/
def Overcrossing (p q : G.CorePoint) : Prop := G.location p = G.location q ∧ G.depthCoord p < G.depthCoord q

def heightFunction (r : G.Strand) (t : ℝ) := (G.projectedCore r t).2

/-- Contact with a coupon in the plane is permitted exactly at an attached band end. -/
def AttachedAt (p : G.CorePoint) (c : Fin G.coupons) : Prop :=
  match p.1 with
  | .inr _ => False
  | .inl b => ∃ e side i, p.2.val = e.coordinate ∧ G.ends (b,e) = .coupon c side i

end RibbonSurface

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- A regular planar diagram drawn from its smooth, embedded standard-position lift. -/
structure StandardProjection (G : ColoredRibbonSurface C s t) where
  frame : Fin G.surface.coupons → CouponFrame
  flat : ∀ q, (frame q).Realizes (G.surface.coupon q)
  disjoint_frames : Pairwise (fun p q ↦ Disjoint (frame p).rectangle (frame q).rectangle)
  band_blackboard : ∀ b, (G.surface.band b).IsBlackboard
  annulus_blackboard : ∀ a, (G.surface.annulus a).IsBlackboard
  coupon_blackboard : ∀ q, (G.surface.coupon q).IsBlackboard
  regular : ∀ p, G.surface.tangent p ≠ 0
  separated_depth : ∀ p q, p ≠ q → G.surface.location p = G.surface.location q →
    G.surface.depthCoord p ≠ G.surface.depthCoord q
  double_points : ∀ p q r, G.surface.Overcrossing p q →
    G.surface.location r = G.surface.location p → r = p ∨ r = q
  transverse : ∀ p q, G.surface.Overcrossing p q →
    pictureArea (G.surface.tangent p) (G.surface.tangent q) ≠ 0
  interior_crossings : ∀ p q, G.surface.Overcrossing p q →
    G.surface.InteriorParameter p ∧ G.surface.InteriorParameter q
  coupon_contacts : ∀ p q, G.surface.location p ∈ (frame q).rectangle ↔ G.surface.AttachedAt p q

/-- A generator expression in the tangle subcategory contains no elementary coupons. -/
def _root_.Turaev94.RibbonWord.CouponFree {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {s t : List (SignedColor C)} : RibbonWord s t → Prop
  | .id _ => True
  | .ofGenerator (.coupon _) => False
  | .ofGenerator _ => True
  | .comp f g | .tensor f g => f.CouponFree ∧ g.CouponFree

theorem _root_.Turaev94.RibbonWord.couponFree_crossing (sign : CrossingSign) (a b : SignedColor C) :
    (RibbonWord.crossing sign a b).CouponFree := by
  cases a <;> cases b <;> simp [RibbonWord.crossing, RibbonWord.t, RibbonWord.y, RibbonWord.CouponFree]

namespace StandardProjection

variable {G : ColoredRibbonSurface C s t}

/-- Events of a projected ribbon graph, prior to testing whether the event occurs. -/
inductive Event (G : ColoredRibbonSurface C s t)
  | crossing (over under : G.surface.CorePoint)
  | minimum (p : G.surface.CorePoint)
  | maximum (p : G.surface.CorePoint)
  | coupon (q : Fin G.surface.coupons)

namespace Event

def Occurs : Event G → Prop
  | .crossing p q => G.surface.Overcrossing p q
  | .minimum p => G.surface.InteriorParameter p ∧
    IsLocalMin (G.surface.heightFunction p.1) p.2.val
  | .maximum p => G.surface.InteriorParameter p ∧
    IsLocalMax (G.surface.heightFunction p.1) p.2.val
  | .coupon _ => True

/-- The vertical extent reserved for a feature in a horizontal slicing. -/
def lower (D : StandardProjection G) : Event G → ℝ
  | .crossing p _ | .minimum p | .maximum p => (G.surface.location p).2
  | .coupon q => (D.frame q).bottom

def upper (D : StandardProjection G) : Event G → ℝ
  | .crossing p _ | .minimum p | .maximum p => (G.surface.location p).2
  | .coupon q => (D.frame q).top

/-- Horizontal extent of the local event at its central level. -/
def left (D : StandardProjection G) : Event G → ℝ
  | .crossing p _ | .minimum p | .maximum p => (G.surface.location p).1
  | .coupon q => (D.frame q).left

def right (D : StandardProjection G) : Event G → ℝ
  | .crossing p _ | .minimum p | .maximum p => (G.surface.location p).1
  | .coupon q => (D.frame q).right

end Event

/-- Generic horizontal position: the finite crossing, extremum, and coupon events can be
isolated in disjoint horizontal strips. Every height critical point is a nondegenerate interior extremum. -/
structure IsGeneric (D : StandardProjection G) : Prop where
  finite : {e : Event G | e.Occurs}.Finite
  isolated : ∀ e f : Event G, e.Occurs → f.Occurs → e ≠ f → e.upper D < f.lower D ∨ f.upper D < e.lower D
  critical_extremum : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
    (Event.minimum p).Occurs ∨ (Event.maximum p).Occurs
  min_nondegenerate : ∀ p : G.surface.CorePoint, (Event.minimum p).Occurs →
    0 < deriv (deriv (G.surface.heightFunction p.1)) p.2.val
  max_nondegenerate : ∀ p : G.surface.CorePoint, (Event.maximum p).Occurs →
    deriv (deriv (G.surface.heightFunction p.1)) p.2.val < 0

/-- Actual color of a directed core, independently of where it meets a horizontal level. -/
def strandColor (G : ColoredRibbonSurface C s t) : G.surface.Strand → C
  | .inl b => G.bandColor b
  | .inr a => G.annulusColor a

/-- Signed color at a point where height is a regular local coordinate on the core. -/
def regularColor (G : ColoredRibbonSurface C s t) (p : G.surface.CorePoint)
    (_ : (G.surface.tangent p).2 ≠ 0) : SignedColor C :=
  if 0 < G.surface.direction p.1 * (G.surface.tangent p).2 then
    .up (strandColor G p.1) else .down (strandColor G p.1)

/-- An ordered enumeration of the ordinary branch points in a specified part of a horizontal
cut. The completeness and strict left-to-right order determine the enumeration uniquely. -/
structure CutContext (G : ColoredRibbonSurface C s t) (z : ℝ) (xRange : Set ℝ) where
  points : List G.surface.CorePoint
  complete : ∀ p, p ∈ points ↔ (G.surface.location p).2 = z ∧ (G.surface.location p).1 ∈ xRange
  ordered : points.Pairwise (fun p q ↦ (G.surface.location p).1 < (G.surface.location q).1)
  regular : ∀ p ∈ points, (G.surface.tangent p).2 ≠ 0

def CutContext.colors {z : ℝ} {R : Set ℝ} (L : CutContext G z R) : List (SignedColor C) :=
  L.points.attach.map fun p ↦ regularColor G p.val (L.regular p.val p.property)

/-- The elementary type of a regular feature on the actual projected and colored surface.
At a crossing both slopes are taken with respect to height; a larger slope puts its branch
on the left just below the crossing. -/
inductive LocalFeature (G : ColoredRibbonSurface C s t)
  | crossing (over under : G.surface.CorePoint) (occurs : G.surface.Overcrossing over under)
      (overRegular : (G.surface.tangent over).2 ≠ 0)
      (underRegular : (G.surface.tangent under).2 ≠ 0)
  | minimum (p : G.surface.CorePoint) (occurs : (Event.minimum p).Occurs)
  | maximum (p : G.surface.CorePoint) (occurs : (Event.maximum p).Occurs)
  | coupon (q : Fin G.surface.coupons)

namespace LocalFeature

/-- The geometric event recorded in the list of singular levels. -/
def event : LocalFeature G → Event G
  | .crossing p q _ _ _ => .crossing p q
  | .minimum p _ => .minimum p
  | .maximum p _ => .maximum p
  | .coupon q => .coupon q

theorem occurs (e : LocalFeature G) : e.event.Occurs := by
  cases e with
  | crossing _ _ h _ _ => exact h
  | minimum _ h => exact h
  | maximum _ h => exact h
  | coupon => trivial

/-- The local word read from the overpass, height slopes, core orientations and coupon label.
At either kind of extremum a right-pointing core gives the positive cup or cap. -/
def read : LocalFeature G → (a : List (SignedColor C)) × (b : List (SignedColor C)) × RibbonWord a b
  | .crossing p q _ hp hq =>
    let a := regularColor G p hp
    let b := regularColor G q hq
    let slope (r : G.surface.CorePoint) := (G.surface.tangent r).1 / (G.surface.tangent r).2
    if slope q < slope p then ⟨_, _, RibbonWord.crossing .pos a b⟩
    else ⟨_, _, RibbonWord.crossing .neg b a⟩
  | .minimum p _ =>
    let V := strandColor G p.1
    if 0 < G.surface.direction p.1 * (G.surface.tangent p).1
    then ⟨_, _, .ofGenerator (.cup V)⟩ else ⟨_, _, .cupNeg V⟩
  | .maximum p _ =>
    let V := strandColor G p.1
    if 0 < G.surface.direction p.1 * (G.surface.tangent p).1
    then ⟨_, _, .ofGenerator (.cap V)⟩ else ⟨_, _, .capNeg V⟩
  | .coupon q => ⟨_, _, .ofGenerator (.coupon (G.couponColor q))⟩

end LocalFeature

/-- A horizontal slice carrying one event. At its center level the ordinary branches on
either side of the feature are read from the entire fiber of the projected cores. -/
structure HorizontalSlice (D : StandardProjection G) where
  feature : LocalFeature G
  leftContext : CutContext G ((feature.event.lower D + feature.event.upper D) / 2) (Iio (feature.event.left D))
  rightContext : CutContext G ((feature.event.lower D + feature.event.upper D) / 2) (Ioi (feature.event.right D))

namespace HorizontalSlice

def bottom {D : StandardProjection G} (S : HorizontalSlice D) :=
  (S.leftContext.colors ++ S.feature.read.1) ++ S.rightContext.colors

def top {D : StandardProjection G} (S : HorizontalSlice D) :=
  (S.leftContext.colors ++ S.feature.read.2.1) ++ S.rightContext.colors

/-- Juxtaposition of the local word with the actual neighboring directed branches. -/
def word {D : StandardProjection G} (S : HorizontalSlice D) : RibbonWord S.bottom S.top :=
  ((RibbonWord.id S.leftContext.colors).tensor S.feature.read.2.2).tensor (.id S.rightContext.colors)

end HorizontalSlice

/-- Ordered horizontal slices with matching signed cuts. -/
inductive Slices (D : StandardProjection G) : List (SignedColor C) → List (SignedColor C) → Type _
  | vertical (a) : Slices D a a
  | step (S : HorizontalSlice D) {b} (rest : Slices D S.top b) : Slices D S.bottom b

def Slices.events {D : StandardProjection G} {a b} : Slices D a b → List (Event G)
  | .vertical _ => []
  | .step S rest => S.feature.event :: rest.events

def Slices.readWord {D : StandardProjection G} {a b} : Slices D a b → RibbonWord a b
  | .vertical a => .id a
  | .step S rest => S.word.comp rest.readWord

/-- A complete slicing of a standard-position diagram. Every geometric event occurs once,
between its actual neighbors, in strictly increasing order. In particular, an empty list
can present only a diagram without crossings, extrema, or coupons. -/
structure SlicedProjection (D : StandardProjection G) where
  generic : D.IsGeneric
  slices : Slices D s t
  complete : ∀ e : Event G, e ∈ slices.events ↔ e.Occurs
  ordered : slices.events.Pairwise fun e f ↦ e.upper D < f.lower D

/-- I.4.3's word of a complete geometric slicing, read in increasing order of height. -/
def SlicedProjection.readWord {D : StandardProjection G} (d : SlicedProjection D) : RibbonWord s t :=
  d.slices.readWord

/-- Categorical evaluation of the word read from a standard-position projection. -/
def SlicedProjection.evalDiagram [BraidedCategory C] [BalancedCategory C]
    {D : StandardProjection G} (d : SlicedProjection D) : boundaryObject s ⟶ boundaryObject t :=
  evalWord d.readWord

/-- Recover the isotopy class of the actual standard-position lift. -/
def SlicedProjection.realization {D : StandardProjection G} (_ : SlicedProjection D) :
    RibbonGraphHom C s t := G.isotopyClass

end StandardProjection

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (s : List (SignedColor C))

theorem vertical_core (i : Fin s.length) (z : ℝ) :
    (verticalTangle s).val.surface.projectedCore (.inl i) z = ((i.val : ℝ) + 1, z) := by
  change picture (rectangleParam i (1 / 2, z)) = _
  rw [rectangleParam_apply]
  apply Prod.ext
  · change (i.val : ℝ) + 1 - 1 / 10 + (1 / 2) / 5 = _
    ring
  · rfl

theorem vertical_tangent (p : (verticalTangle s).val.surface.CorePoint) :
    (verticalTangle s).val.surface.tangent p = (0, 1) := by
  obtain ⟨i|a,z⟩ := p
  · change deriv ((verticalTangle s).val.surface.projectedCore (.inl i)) z.val = _
    rw [funext (vertical_core s i)]
    exact (HasDerivAt.prodMk (hasDerivAt_const z.val ((i.val : ℝ) + 1))
      (hasDerivAt_id z.val)).deriv
  · exact a.elim0

theorem vertical_injective :
    Function.Injective (verticalTangle s).val.surface.location := by
  rintro ⟨i|a,z⟩ ⟨j|b,w⟩ h
  · change (verticalTangle s).val.surface.projectedCore (.inl i) z.val =
      (verticalTangle s).val.surface.projectedCore (.inl j) w.val at h
    rw [vertical_core s i z.val, vertical_core s j w.val] at h
    have hij : (i.val : ℝ) = j.val := add_right_cancel (congrArg Prod.fst h)
    have he : i = j := Fin.ext (Nat.cast_injective (R := ℝ) hij)
    subst j
    have hzw : z = w := Subtype.ext (congrArg Prod.snd h)
    subst w
    rfl
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

/-- The vertical identity tangle is in blackboard position for every signed boundary word. -/
def verticalProjection : StandardProjection (verticalTangle s).val where
  frame q := q.elim0
  flat q := q.elim0
  disjoint_frames q := q.elim0
  band_blackboard i := by
    intro p _
    change 0 < pictureArea (picture (fderiv ℝ (rectangleParam i) p (1,0)))
      (picture (fderiv ℝ (rectangleParam i) p (0,1)))
    rw [rectangleParam_fderiv]
    norm_num [pictureArea, picture, verticalLinear]
  annulus_blackboard a := a.elim0
  coupon_blackboard q := q.elim0
  regular p := by rw [vertical_tangent]; exact fun h ↦ one_ne_zero (congrArg Prod.snd h)
  separated_depth p q hp h := (hp (vertical_injective s h)).elim
  double_points p q _ hp := (lt_irrefl _ ((vertical_injective s hp.1) ▸ hp.2)).elim
  transverse p q hp := (lt_irrefl _ ((vertical_injective s hp.1) ▸ hp.2)).elim
  interior_crossings p q hp := (lt_irrefl _ ((vertical_injective s hp.1) ▸ hp.2)).elim
  coupon_contacts _ q := q.elim0

theorem vertical_no_event (e : Event (verticalTangle s).val) : ¬ e.Occurs := by
  cases e with
  | crossing p q => exact fun h ↦ lt_irrefl _ ((vertical_injective s h.1) ▸ h.2)
  | minimum p =>
    obtain ⟨i|a,z⟩ := p
    · intro h
      have he := h.2.deriv_eq_zero
      change deriv (fun t ↦ ((verticalTangle s).val.surface.projectedCore (.inl i) t).2) z.val = 0 at he
      rw [funext (vertical_core s i)] at he
      exact one_ne_zero ((hasDerivAt_id z.val).deriv.symm.trans he)
    · exact a.elim0
  | maximum p =>
    obtain ⟨i|a,z⟩ := p
    · intro h
      have he := h.2.deriv_eq_zero
      change deriv (fun t ↦ ((verticalTangle s).val.surface.projectedCore (.inl i) t).2) z.val = 0 at he
      rw [funext (vertical_core s i)] at he
      exact one_ne_zero ((hasDerivAt_id z.val).deriv.symm.trans he)
    · exact a.elim0
  | coupon q => exact q.elim0

/-- The vertical tangle has an empty list of singular levels. -/
def verticalSlicing : SlicedProjection (verticalProjection s) where
  generic :=
    { finite := Set.finite_empty.subset (fun _ h ↦ (vertical_no_event s _ h).elim)
      isolated := fun e _ h ↦ (vertical_no_event s e h).elim
      critical_extremum := by
        intro p h
        rw [vertical_tangent] at h
        exact (one_ne_zero h).elim
      min_nondegenerate := fun _ h ↦ (vertical_no_event s _ h).elim
      max_nondegenerate := fun _ h ↦ (vertical_no_event s _ h).elim }
  slices := .vertical s
  complete e := ⟨fun h ↦ (List.not_mem_nil h).elim, fun h ↦ (vertical_no_event s e h).elim⟩
  ordered := List.Pairwise.nil

@[simp]
theorem verticalSlicing_readWord : (verticalSlicing s).readWord = RibbonWord.id s := rfl

end StandardProjection

end

end Turaev94.RibbonGraphs
