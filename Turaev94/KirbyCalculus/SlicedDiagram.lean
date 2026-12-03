/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.DiagramRelations
public import Turaev94.ModularCategories.Basic
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Sliced diagrams of surgery pairs and the Kirby-color sum

In an ordered slice, a strand carries either a surgery-component number or a
fixed graph color. Only fixed strands meet coupons. Consecutive cuts have
matching endpoints. The finite graph obtained by joining ports through each
slice checks that every surgery-component number labels precisely one circle.
Substitution colors every occurrence of that circle at once (II.2.2–2.3).
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory TauCeti

universe u v

/-- Replace the color of a strand, preserving the direction of its core. -/
def mapStrand (f : A → B) : SignedColor A → SignedColor B
  | .down a => .down (f a)
  | .up a => .up (f a)

/-- The surgery strand number or fixed graph color of an unoriented strand. -/
def strandLabel : SignedColor A → A
  | .down a | .up a => a

/-- The sign +1 points downwards at an ordinary cut (I.2.3). -/
def strandDirection : SignedColor A → ℤ
  | .down _ => 1
  | .up _ => -1

/-- The integer sign of a framed crossing or twist. -/
def signValue : CrossingSign → ℤ
  | .pos => 1
  | .neg => -1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {m : ℕ}

abbrev Mark (m : ℕ) (C : Type u) := SignedColor (Fin m ⊕ C)

/-- An elementary planar event. For a crossing, the sign is the crossing
of the underlying unoriented bands read from bottom to top. -/
inductive MarkedEvent (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] (m : ℕ)
  | cross (sign : CrossingSign) (a b : Mark m C)
  | twist (sign : CrossingSign) (a : Mark m C)
  | cup (sign : CrossingSign) (a : Fin m ⊕ C)
  | cap (sign : CrossingSign) (a : Fin m ⊕ C)
  | coupon (s t : List (SignedColor C)) (f : boundaryObject s ⟶ boundaryObject t)

namespace MarkedEvent

/-- The ordered ports immediately below the event. -/
def bottom : MarkedEvent C m → List (Mark m C)
  | .cross _ a b => [a, b]
  | .twist _ a => [a]
  | .cup _ _ => []
  | .cap .pos a => [.up a, .down a]
  | .cap .neg a => [.down a, .up a]
  | .coupon s _ _ => s.map (mapStrand Sum.inr)

/-- The ordered ports immediately above the event. -/
def top : MarkedEvent C m → List (Mark m C)
  | .cross _ a b => [b, a]
  | .twist _ a => [a]
  | .cup .pos a => [.down a, .up a]
  | .cup .neg a => [.up a, .down a]
  | .cap _ _ => []
  | .coupon _ t _ => t.map (mapStrand Sum.inr)

/-- Substitution on cut lists at a surgery coloring. -/
abbrev coloredCut (color : Fin m → C) (s : List (Mark m C)) :=
  s.map (mapStrand (Sum.elim color id))

omit [Category C] [MonoidalCategory C] [RigidCategory C] in
@[simp]
theorem coloredCut_fixed (color : Fin m → C) (s : List (SignedColor C)) :
    coloredCut color (s.map (mapStrand Sum.inr)) = s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a <;> simp only [coloredCut, List.map_cons, mapStrand, Sum.elim_inr, id_eq] at ih ⊢ <;>
      rw [ih]

/-- Evaluate a single marked event as an ordinary colored word. -/
def colorWord (color : Fin m → C) (e : MarkedEvent C m) :
    RibbonWord (coloredCut color e.bottom) (coloredCut color e.top) :=
  match e with
  | .cross sign a b => .crossing sign (mapStrand (Sum.elim color id) a)
      (mapStrand (Sum.elim color id) b)
  | .twist sign a => .strandTwist sign (mapStrand (Sum.elim color id) a)
  | .cup .pos a => .ofGenerator (.cup (Sum.elim color id a))
  | .cup .neg a => .cupNeg (Sum.elim color id a)
  | .cap .pos a => .ofGenerator (.cap (Sum.elim color id a))
  | .cap .neg a => .capNeg (Sum.elim color id a)
  | .coupon s t f => (RibbonWord.ofGenerator (.coupon f)).castBoundary
      (coloredCut_fixed color s).symm (coloredCut_fixed color t).symm

end MarkedEvent

/-- A single horizontal strip with vertical strands on either side. -/
structure MarkedSlice (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] (m : ℕ) where
  left : List (Mark m C)
  event : MarkedEvent C m
  right : List (Mark m C)

namespace MarkedSlice

def bottom (s : MarkedSlice C m) := s.left ++ s.event.bottom ++ s.right
def top (s : MarkedSlice C m) := s.left ++ s.event.top ++ s.right

/-- Edges through the strip on grid vertices (cut number, port number). Each
cup or cap joins two ports on the same cut. Coupons terminate the graph strands. -/
def edges (s : MarkedSlice C m) (level : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let b (j : ℕ) := (level, s.left.length + j)
  let t (j : ℕ) := (level + 1, s.left.length + j)
  let middle := match s.event with
    | .cross _ _ _ => [(b 0, t 1), (b 1, t 0)]
    | .twist _ _ => [(b 0, t 0)]
    | .cup _ _ => [(t 0, t 1)]
    | .cap _ _ => [(b 0, b 1)]
    | .coupon _ _ _ => []
  ((List.range s.left.length).map fun j ↦ ((level, j), (level + 1, j))) ++ middle ++
    (List.range s.right.length).map fun j ↦
      (b (s.event.bottom.length + j), t (s.event.top.length + j))

/-- Color the entire strip, including its two vertical contexts. -/
def colorWord (s : MarkedSlice C m) (color : Fin m → C) :
    RibbonWord (MarkedEvent.coloredCut color s.bottom) (MarkedEvent.coloredCut color s.top) := by
  unfold bottom top MarkedEvent.coloredCut
  simp only [List.map_append]
  exact (((RibbonWord.id _).tensor (s.event.colorWord color)).tensor (.id _))

end MarkedSlice

/-- A sequence of strips with matching ordered cut lists. -/
inductive MarkedMovie : List (Mark m C) → List (Mark m C) → Type (max u v)
  | vertical (s) : MarkedMovie s s
  | step (slice : MarkedSlice C m) {t} (rest : MarkedMovie slice.top t) : MarkedMovie slice.bottom t

namespace MarkedMovie

/-- The strips in increasing order of height. -/
def slices {s t : List (Mark m C)} : MarkedMovie s t → List (MarkedSlice C m)
  | .vertical _ => []
  | .step slice rest => slice :: rest.slices

/-- Substitute one color per numbered component throughout the movie. -/
def colorWord (color : Fin m → C) {s t : List (Mark m C)} :
    MarkedMovie s t → RibbonWord (MarkedEvent.coloredCut color s) (MarkedEvent.coloredCut color t)
  | .vertical _ => .id _
  | .step slice rest => (slice.colorWord color).comp (rest.colorWord color)

/-- Located ports carrying the specified surgery-component number. All ports
of a closed movie occur below some event, since the final cut is empty. -/
def ports (d : MarkedMovie ([] : List (Mark m C)) []) (i : Fin m) : Set (ℕ × ℕ) :=
  {p | ∃ s ∈ d.slices[p.1]?, ∃ a ∈ s.bottom[p.2]?, strandLabel a = .inl i}

/-- Incidence between two ports through one elementary strip. -/
def adjacent (d : MarkedMovie ([] : List (Mark m C)) []) (a b : ℕ × ℕ) : Prop :=
  ∃ (n : ℕ) (s : MarkedSlice C m), d.slices[n]? = some s ∧ ((a,b) ∈ s.edges n ∨ (b,a) ∈ s.edges n)

end MarkedMovie

/-- A closed diagram in horizontal slices, with precisely one connected circle
for each surgery label. All remaining strands and coupons belong to Ω. -/
structure SlicedSurgeryDiagram (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] (m : ℕ) where
  movie : MarkedMovie ([] : List (Mark m C)) []
  component : ∀ i, ∃ p ∈ movie.ports i, ∀ q ∈ movie.ports i, Relation.ReflTransGen movie.adjacent p q

namespace SlicedSurgeryDiagram

variable {K I : Type*} [CommRing K] [Fintype I]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C]

/-- The value of a closed word lies directly in the endomorphisms of the unit. -/
noncomputable def coloredValue (d : SlicedSurgeryDiagram C m) (F : TuraevColors K C I)
    (color : Fin m → I) : K :=
  (Equiv.ofBijective (algebraMap K (End (𝟙_ C))) F.unitSchur).symm
    (End.of (evalWord (d.movie.colorWord (F.obj ∘ color))))

/-- Turaev's Kirby-color sum for the link and graph on the sliced presentation of II.2.3. -/
noncomputable def kirbySum (d : SlicedSurgeryDiagram C m) (F : TuraevColors K C I) : K := by
  classical
  exact ∑ color, (∏ i, F.colorDim (color i)) * d.coloredValue F color

end SlicedSurgeryDiagram

end Turaev94.KirbyCalculus
