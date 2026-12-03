/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.FennRourke
public import Turaev94.RibbonGraphs.Isotopy

/-!
# Kirby handle slides and moves of surgery pairs

A band sum has a pair-of-pants neighborhood with its two incoming boundary
circles on the moving component and a framed push-off of the stationary
component. The outgoing circle is the slid component. The embedded pants
and the push-off annulus record the band in the complement of the remaining
surgery components and colored graph (lecture note §§2.3, 6).

Diagram isotopy lifts to simultaneous smooth ambient isotopy of the two
embedded pieces. Link parameters can change by an oriented circle
diffeomorphism. Ribbon charts may change while preserving their oriented
embedded pieces, attachments, directions and colors.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs Set
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The spatial curve of a component at any real angular parameter. -/
def LinkProjection.curve {m : ℕ} (D : LinkProjection m) (i : Fin m) (t : ℝ) : Space :=
  ((D.plane i t).re, -D.depth i t, (D.plane i t).im)

/-- A compact model of an oriented pair of pants in the complex plane. -/
def pantsDomain : Set ℂ :=
  {p | ‖p‖ ≤ 3 ∧ 1 / 4 ≤ ‖p + 1‖ ∧ 1 / 4 ≤ ‖p - 1‖}

/-- An embedded smooth pair of pants, oriented by its planar coordinates. -/
structure EmbeddedPants where
  chart : ℂ → Space
  smooth : ContDiff ℝ (⊤ : ℕ∞) chart
  regular : ∀ p ∈ pantsDomain, Function.Injective (fderiv ℝ chart p)
  embedded : InjOn chart pantsDomain

/-- A Kirby handle slide using an oriented band sum with a framed parallel
copy of the stationary component. The parallel annulus identifies the two
cores. Its linking number records the stationary component's absolute framing.
The inner boundary circles use counterclockwise parameters as the incoming cores. -/
structure HandleSlide {m : ℕ} (P Q : SurgeryPair C m) where
  moving : Fin m
  stationary : Fin m
  different : moving ≠ stationary
  components : Fin m ≃ Fin m
  sameDirection : Bool
  parallel : FramedLinkDiagram 2
  original : ∀ t, parallel.curve 0 t = P.link.curve stationary t
  longitude : parallel.linkingMatrix 0 1 = P.link.framing stationary
  annulus : Annulus
  inner : ∀ t ∈ Icc (0 : ℝ) 1, annulus.param (t,0) = parallel.curve 0 (2 * Real.pi * t)
  outer : ∀ t ∈ Icc (0 : ℝ) 1, annulus.param (t,1) = parallel.curve 1 (2 * Real.pi * t)
  annulus_disjoint : ∀ i, i ≠ stationary → Disjoint annulus.support (range (P.link.curve i))
  annulus_graph : Disjoint annulus.support P.graph.surface.support
  pants : EmbeddedPants
  bottom_moving : ∀ t, pants.chart (circleMap (-1) (1 / 4) t) = P.link.curve moving t
  bottom_parallel : ∀ t, pants.chart (circleMap 1 (1 / 4) t) =
    parallel.curve 1 (if sameDirection then t else -t)
  top : ∀ t, pants.chart (circleMap 0 3 t) = Q.link.curve (components moving) t
  pants_annulus : pants.chart '' pantsDomain ∩ annulus.support = range (parallel.curve 1)
  pants_disjoint : ∀ i, i ≠ moving → Disjoint (pants.chart '' pantsDomain) (range (P.link.curve i))
  pants_graph : Disjoint (pants.chart '' pantsDomain) P.graph.surface.support
  curves_eq : ∀ i, i ≠ moving → ∀ t, Q.link.curve (components i) t = P.link.curve i t
  other_framings : ∀ i, i ≠ moving → Q.link.framing (components i) = P.link.framing i
  new_framing : Q.link.framing (components moving) = P.link.framing moving +
    P.link.framing stationary + (if sameDirection then 2 else -2) *
      P.link.linkingMatrix moving stationary
  graph_eq : Q.graph = P.graph

/-- A smooth family of diffeomorphisms of Euclidean three-space starting at the identity.
Intermediate projections of the surgery pair can have Reidemeister singularities. -/
structure SpaceIsotopy where
  forward : ℝ × Space → Space
  backward : ℝ × Space → Space
  smooth : ContDiff ℝ (⊤ : ℕ∞) forward
  smooth_inv : ContDiff ℝ (⊤ : ℕ∞) backward
  left_inv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, backward (t,forward (t,p)) = p
  right_inv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, forward (t,backward (t,p)) = p
  start : ∀ p, forward (0,p) = p

/-- A lift to the real line of an orientation-preserving smooth reparametrization of the circle. -/
structure AngularReparametrization where
  angle : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) angle
  regular : ∀ t, 0 < deriv angle t
  degree_one : ∀ t, angle (t + 2 * Real.pi) = angle t + 2 * Real.pi

/-- A framed diagram isotopy of a surgery pair in the three-sphere's Euclidean chart.
The image presentation transports the original patch parameters by the same ambient map
as the link. Matching by the identity at the endpoint allows new ribbon charts on that
embedded image. -/
structure DiagramIsotopy {m : ℕ} (P Q : SurgeryPair C m) where
  ambient : SpaceIsotopy
  components : Fin m ≃ Fin m
  reparam : Fin m → AngularReparametrization
  curves_eq : ∀ i t, Q.link.curve (components i) ((reparam i).angle t) =
    ambient.forward (1,P.link.curve i t)
  framings_eq : ∀ i, Q.link.framing (components i) = P.link.framing i
  image : ColoredRibbonSurface C [] []
  transport : ColoredReplacement (fun p q ↦ q = ambient.forward (1,p)) P.graph image
  endpoint : ColoredMatching AmbientIsotopy.refl image Q.graph

/-- Two presentations of the same unoriented framed surgery link and the same fixed
colored graph. Equality of the spatial curve images permits reparametrization in either
direction independently on each component (Turaev II.2.2.1 and II.2.3.1). -/
def SameUnorientedPresentation {m : ℕ} (P Q : SurgeryPair C m) : Prop :=
  P.graph = Q.graph ∧ ∃ labels : Fin m ≃ Fin m, ∀ i,
    range (P.link.curve i) = range (Q.link.curve (labels i)) ∧
    P.link.framing i = Q.link.framing (labels i)

theorem SameUnorientedPresentation.refl {m : ℕ} (P : SurgeryPair C m) :
    SameUnorientedPresentation P P := ⟨rfl, Equiv.refl _, fun _ ↦ ⟨rfl,rfl⟩⟩

/-- A geometric Kirby transformation between two surgery diagrams. The relation generated
by these transformations includes inverses and finite successions of moves. -/
inductive KirbyMove : (Σ m, SurgeryPair C m) → (Σ m, SurgeryPair C m) → Prop
  | isotopy {m} {P Q : SurgeryPair C m} (h : DiagramIsotopy P Q) :
      KirbyMove ⟨m,P⟩ ⟨m,Q⟩
  | fennRourke {m} {P : SurgeryPair C m} {Q : SurgeryPair C (m + 1)} (h : FennRourkeInsertion P Q) :
      KirbyMove ⟨m,P⟩ ⟨m+1,Q⟩
  | separated {m} (P : SurgeryPair C m) (disk : P.SeparatedDisk) (sign : KirbySign) :
      KirbyMove ⟨m,P⟩ ⟨m+1,P.insertKirbyCircle disk sign⟩
  | slide {m} {P Q : SurgeryPair C m} (h : HandleSlide P Q) :
      KirbyMove ⟨m,P⟩ ⟨m,Q⟩

/-- The equivalence relation generated by geometric Kirby moves in either direction. -/
abbrev KirbyEquivalent (P Q : Σ m, SurgeryPair C m) := Relation.EqvGen KirbyMove P Q

end Turaev94.KirbyCalculus
