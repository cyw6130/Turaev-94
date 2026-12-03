/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.LinkDiagram
public import Turaev94.RibbonGraphs.Coloring

/-!
# Surgery links with disjoint colored ribbon graphs

The link is given with its regular projection and three-dimensional lift.
The embedded closed ribbon graph occupies the slab inside the same copy of
Euclidean three-space in the oriented sphere (Turaev 1994, II.2.3 and II.3.1).
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs

/-- A framed surgery link and a disjoint closed v-colored ribbon graph. -/
structure SurgeryPair (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C] (m : ℕ) where
  link : FramedLinkDiagram m
  graph : ColoredRibbonSurface C [] []
  disjoint : Disjoint (Set.range link.lifted) graph.surface.support

end Turaev94.KirbyCalculus
