/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainNormalization
public import Turaev94.RibbonGraphs.CategoryProofs.SeamWalk

/-!
# Charts following the direction of the band

When a core starts at the top, reverse both coordinates. This preserves the
surface orientation and puts the selected lateral boundary at width one,
independently of the original direction.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

/-- Change between parameter coordinates and distance along a directed band. -/
noncomputable def Base.directedCoordinates (a : Base) : SquareReparam where
  toFun p := (a.atDistance p.1,a.atDistance p.2)
  smooth := by dsimp [Base.atDistance]; fun_prop
  bijective := by
    have inv : Involutive (fun p : ℝ × ℝ ↦ (a.atDistance p.1,a.atDistance p.2)) :=
      fun p ↦ Prod.ext (a.atDistance_involutive p.1) (a.atDistance_involutive p.2)
    have into (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
        (a.atDistance p.1,a.atDistance p.2) ∈ unitSquare :=
      ⟨a.mapsTo_atDistance hp.1,a.mapsTo_atDistance hp.2⟩
    exact ⟨fun _ hp ↦ into _ hp,inv.injective.injOn,fun p hp ↦ ⟨_,into p hp,inv p⟩⟩
  positive p _ := by
    cases a with
    | bottom =>
      have eq : (fun q : ℝ × ℝ ↦ (Base.bottom.atDistance q.1,Base.bottom.atDistance q.2)) = id := by
        funext q; simp [Base.atDistance,Base.coordinate,Base.inwardSign]
      rw [eq]; simp [stripDet]
    | top =>
      have eq : (fun q : ℝ × ℝ ↦ (Base.top.atDistance q.1,Base.top.atDistance q.2)) =
          fun q ↦ (1,1)-q := by funext q; apply Prod.ext <;> simp [Base.atDistance,Base.coordinate,Base.inwardSign,sub_eq_add_neg]
      have dh : HasFDerivAt (fun q : ℝ × ℝ ↦ (1,1)-q) (-ContinuousLinearMap.id ℝ _) p :=
        (hasFDerivAt_id p).const_sub (1,1)
      rw [eq,dh.fderiv]
      norm_num [stripDet]

/-- Parametrize a band in the direction of its core, with its start at parameter zero. -/
noncomputable def Band.forward (B : Band) : Band := ⟨B.toRectangle.reparam B.start.directedCoordinates,.bottom⟩

theorem Band.forward_param (B : Band) (u t : ℝ) :
    B.forward.param (u,t) = B.param (B.start.atDistance u,B.start.atDistance t) := rfl

theorem Band.forward_support (B : Band) : B.forward.support = B.support := by
  change (B.param ∘ B.start.directedCoordinates.toFun) '' unitSquare = B.param '' unitSquare
  rw [image_comp,B.start.directedCoordinates.bijective.image_eq]

theorem Band.forward_orientedSupport (B : Band) : B.forward.orientedSupport = B.orientedSupport :=
  B.toSmoothPatch.reparam_orientedSupport B.start.directedCoordinates

theorem Band.forward_directedSide (B : Band) : B.forward.directedSide = B.directedSide := by
  let s := if B.start = .bottom then (1:ℝ) else 0
  have hs : B.start.atDistance 1 = s := by cases h : B.start <;> norm_num [s,h,Base.atDistance,Base.coordinate,Base.inwardSign]
  change (fun t ↦ B.param (B.start.atDistance 1,B.start.atDistance t)) '' Icc 0 1 = _
  rw [hs, ← image_image (fun t ↦ B.param (s,t)) B.start.atDistance]
  apply congrArg
  apply Subset.antisymm (image_subset_iff.mpr B.start.mapsTo_atDistance)
  exact fun t ht ↦ ⟨_,B.start.mapsTo_atDistance ht,B.start.atDistance_involutive t⟩

theorem Band.forward_base (B : Band) (a : Base) :
    B.forward.base a = B.base (if a = .bottom then B.start else B.start.opposite) := by
  let b := if a = .bottom then B.start else B.start.opposite
  have ab : B.start.atDistance a.coordinate = b.coordinate := by
    cases a <;> cases h : B.start <;> norm_num [b,h,Base.atDistance,Base.coordinate,Base.inwardSign,Base.opposite]
  change (fun x ↦ B.param (B.start.atDistance x,B.start.atDistance a.coordinate)) '' Icc 0 1 = _
  rw [ab, ← image_image (fun x ↦ B.param (x,b.coordinate)) B.start.atDistance]
  apply congrArg
  apply Subset.antisymm (image_subset_iff.mpr B.start.mapsTo_atDistance)
  exact fun t ht ↦ ⟨_,B.start.mapsTo_atDistance ht,B.start.atDistance_involutive t⟩

end Turaev94.RibbonGraphs
