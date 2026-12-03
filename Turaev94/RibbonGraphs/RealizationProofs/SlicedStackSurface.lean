/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackComponents
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackPieces
public import Turaev94.RibbonGraphs.RealizationProofs.StrandCharts
public import Turaev94.RibbonGraphs.CategoryProofs.StackExistence
public import Turaev94.RibbonGraphs.Projection

/-!
# A stacked representative with explicit longitudinal charts

The component ordering identifies the germ of the core on every strip.
The charts on old annuli are their original parametrizations followed by
height compression. The numbering, colors, and coupon labels come from the
geometric stack construction.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.ChainPieces

open Set CategoryTheory StackAssembly
open scoped Topology

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t : List (SignedColor C)}
    {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
    (P : ChainPieces G H)

def joinedBand (A : OpenComponent G H) : Band :=
  ((P.exists_component_coreChart A.val).1 A.property).choose

theorem joinedBand_spec (A : OpenComponent G H) : JoinedBand.PresentsBand A (P.joinedBand A) ∧
    Nonempty (JoinedBand.CoreChart P A.val (fun u ↦ (P.joinedBand A).param (1/2,u))) :=
  ((P.exists_component_coreChart A.val).1 A.property).choose_spec

def joinedAnnulus (A : ClosedComponent G H) : Annulus :=
  ((P.exists_component_coreChart A.val).2 A.property).choose

theorem joinedAnnulus_spec (A : ClosedComponent G H) :
    JoinedBand.PresentsAnnulus A (P.joinedAnnulus A) ∧ (P.joinedAnnulus A).increasing = true ∧
    Nonempty (JoinedBand.CoreChart P A.val (fun u ↦ (P.joinedAnnulus A).param (u,1/2))) :=
  ((P.exists_component_coreChart A.val).2 A.property).choose_spec

/-- The annulus family, including unchanged angular coordinates on old annuli. -/
def stackAnnulus : AnnulusIndex G H → Annulus
  | .inl a => annulusOf G H (.inl a)
  | .inr A => P.joinedAnnulus A

theorem band_presentation (A : OpenComponent G H) :
    (bandOf G H A).SamePresentation (P.joinedBand A) := by
  let h := (P.joinedBand_spec A).1
  let k := bandOf_spec G H A
  exact ⟨h.start.trans k.start.symm,h.support.trans k.support.symm,
    h.orientation.trans k.orientation.symm,h.direction.trans k.direction.symm,
    fun a ↦ (h.bases a).trans (k.bases a).symm⟩

theorem annulus_presentation (a : AnnulusIndex G H) :
    (P.stackAnnulus a).support = (annulusOf G H a).support ∧
    (P.stackAnnulus a).orientedSupport = (annulusOf G H a).orientedSupport ∧
    (P.stackAnnulus a).directedBoundary = (annulusOf G H a).directedBoundary := by
  cases a with
  | inl => exact ⟨rfl,rfl,rfl⟩
  | inr A =>
    let h := (P.joinedAnnulus_spec A).1
    let k := annulusOf_spec G H A
    exact ⟨h.support.trans k.support.symm,h.orientation.trans k.orientation.symm,
      h.direction.trans k.direction.symm⟩

/-- Replace the arbitrary charts in the geometric existence theorem by the
joined charts of this particular family of strips. -/
def strandCharts : (surface G H).StrandCharts where
  band i := P.joinedBand ((bandEquiv G H).symm i)
  annulus i := P.stackAnnulus ((annulusEquiv G H).symm i)
  band_eq i := P.band_presentation ((bandEquiv G H).symm i)
  annulus_support i := (P.annulus_presentation ((annulusEquiv G H).symm i)).1
  annulus_orientation i := (P.annulus_presentation ((annulusEquiv G H).symm i)).2.1
  annulus_direction i := (P.annulus_presentation ((annulusEquiv G H).symm i)).2.2

/-- The colored surface assembled using the specified component core charts. -/
def stack := (coloredSurface G H).withStrandCharts P.strandCharts

theorem nonempty_stackedRepresentative : Nonempty (StackedRepresentative G H P.stack) :=
  (nonempty_representative G H).map (fun S ↦ S.withStrandCharts P.strandCharts)

@[simp] theorem stack_band (A : OpenComponent G H) :
    P.stack.surface.band (bandEquiv G H A) = P.joinedBand A := by
  change P.joinedBand ((bandEquiv G H).symm _) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem stack_annulus (a : AnnulusIndex G H) :
    P.stack.surface.annulus (annulusEquiv G H a) = P.stackAnnulus a := by
  change P.stackAnnulus ((annulusEquiv G H).symm _) = _
  rw [Equiv.symm_apply_apply]

theorem open_coreChart (A : OpenComponent G H) :
    Nonempty (JoinedBand.CoreChart P A.val
      (P.stack.surface.coreCurve (.inl (bandEquiv G H A)))) := by
  change Nonempty (JoinedBand.CoreChart P A.val (fun u ↦ (P.stack.surface.band _).param (1/2,u)))
  rw [P.stack_band A]
  exact (P.joinedBand_spec A).2

theorem closed_coreChart (A : ClosedComponent G H) :
    Nonempty (JoinedBand.CoreChart P A.val
      (P.stack.surface.coreCurve (.inr (annulusEquiv G H (.inr A))))) := by
  change Nonempty (JoinedBand.CoreChart P A.val (fun u ↦ (P.stack.surface.annulus _).param (u,1/2)))
  rw [P.stack_annulus (.inr A)]
  exact (P.joinedAnnulus_spec A).2.2

end

end Turaev94.RibbonGraphs.ChainPieces
