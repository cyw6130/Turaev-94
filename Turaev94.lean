/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation
public import Turaev94.KirbyCalculus.FennRourke
public import Turaev94.KirbyCalculus.HandleSlide
public import Turaev94.KirbyCalculus.LinkDiagram
public import Turaev94.KirbyCalculus.Moves
public import Turaev94.KirbyCalculus.Presentations
public import Turaev94.KirbyCalculus.SlicedDiagram
public import Turaev94.KirbyCalculus.SurgeryEvaluation
public import Turaev94.KirbyCalculus.SurgeryPair
public import Turaev94.ModularCategories.Basic
public import Turaev94.ModularCategories.Fusion
public import Turaev94.ModularCategories.ModularProofs.Balancing
public import Turaev94.ModularCategories.ModularProofs.Fusion
public import Turaev94.ModularCategories.ModularProofs.ModularMatrices
public import Turaev94.ModularCategories.ModularProofs.Orthogonality
public import Turaev94.ModularCategories.ModularProofs.Presentation
public import Turaev94.ModularCategories.Multiplicity
public import Turaev94.ModularCategories.MultiplicityProofs.Composition
public import Turaev94.ModularCategories.MultiplicityProofs.DimensionVector
public import Turaev94.ModularCategories.MultiplicityProofs.HopfMultiplicity
public import Turaev94.ModularCategories.MultiplicityProofs.HopfOperator
public import Turaev94.ModularCategories.MultiplicityProofs.ModularSchur
public import Turaev94.ModularCategories.MultiplicityProofs.PartialTrace
public import Turaev94.ModularCategories.MultiplicityProofs.Schur
public import Turaev94.ModularCategories.MultiplicityProofs.TracePairing
public import Turaev94.RibbonCategories.Basic
public import Turaev94.RibbonGraphs.Bend
public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Coloring
public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Coupon
public import Turaev94.RibbonGraphs.Crossing
public import Turaev94.RibbonGraphs.Diagram
public import Turaev94.RibbonGraphs.DiagramRelations
public import Turaev94.RibbonGraphs.Elementary
public import Turaev94.RibbonGraphs.Generators
public import Turaev94.RibbonGraphs.Isotopy
public import Turaev94.RibbonGraphs.JoinedBands
public import Turaev94.RibbonGraphs.JuxtaposedPieces
public import Turaev94.RibbonGraphs.JuxtaposedSurface
public import Turaev94.RibbonGraphs.Juxtaposition
public import Turaev94.RibbonGraphs.Projection
public import Turaev94.RibbonGraphs.Shear
public import Turaev94.RibbonGraphs.Stacking
public import Turaev94.RibbonGraphs.Surface
public import Turaev94.RibbonGraphs.Twist
public import Turaev94.RibbonGraphs.Vertical
public import Turaev94.RibbonGraphs.WordEvalProofs.Coupons
public import Turaev94.RibbonGraphs.WordEvalProofs.Duality
public import Turaev94.RibbonGraphs.WordEvalProofs.Elementary
public import Turaev94.RibbonGraphs.WordEvalProofs.Fundamental
public import Turaev94.RibbonGraphs.WordEvalProofs.Monoidal
public import Turaev94.RibbonGraphs.WordEvalProofs.Signed
public import Turaev94.RibbonHopf.Basic
public import Turaev94.RibbonHopf.DrinfeldProofs.Antipode
public import Turaev94.RibbonHopf.DrinfeldProofs.Coproduct
public import Turaev94.RibbonHopf.DrinfeldProofs.Expansion
public import Turaev94.RibbonHopf.DrinfeldProofs.Square
public import Turaev94.RibbonHopf.DrinfeldProofs.Unit
public import Turaev94.RibbonHopf.DrinfeldProofs.YangBaxter
public import Turaev94.RibbonHopf.Purification
public import Turaev94.RibbonHopf.Quasimodular
public import Turaev94.RibbonHopf.QuotientProofs.Colors
public import Turaev94.RibbonHopf.QuotientProofs.Ribbon
public import Turaev94.RibbonHopf.QuotientProofs.TraceIdeal
public import Turaev94.RibbonHopf.RepProofs.Closure
public import Turaev94.RibbonHopf.RepProofs.Coevaluation
public import Turaev94.RibbonHopf.RepProofs.Crossing
public import Turaev94.RibbonHopf.RepProofs.Domination
public import Turaev94.RibbonHopf.RepProofs.Duality
public import Turaev94.RibbonHopf.RepProofs.Hexagon
public import Turaev94.RibbonHopf.RepProofs.Monodromy
public import Turaev94.RibbonHopf.RepProofs.Negligibility
public import Turaev94.RibbonHopf.RepProofs.Ribbon
public import Turaev94.RibbonHopf.RepProofs.Subcategory
public import Turaev94.RibbonHopf.RepProofs.Tensor
public import Turaev94.RibbonHopf.RepProofs.Trace
public import Turaev94.RibbonHopf.Representation

/-!
# Turaev’s quantum topology

Public interface for the geometric and algebraic constructions of the 1994 first edition.
-/

@[expose] public section
