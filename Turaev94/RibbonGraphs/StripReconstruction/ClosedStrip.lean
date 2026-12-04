/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# The pieces of a closed strip with one event

At empty input and output the local word must itself have empty boundaries.
Only a coupon can have this type. All of its ports are absent, so there are
no bands. An annulus would have a horizontal tangent and give a second
event.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private theorem eq_of_vertical {s t a b : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
    {D : StandardProjection G} (S : Slices D a b) (h : S.events = []) : a = b := by
  cases S with
  | vertical => rfl
  | step => cases h

private theorem exists_horizontalSlice_of_one {s t a b : List (SignedColor C)}
    {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
    (S : Slices D a b) (h : S.events.length = 1) :
    ∃ L : HorizontalSlice D, L.bottom = a ∧ L.top = b ∧ S.events = [L.feature.event] := by
  cases S with
  | vertical => cases h
  | step L rest =>
    have nil : rest.events = [] := List.length_eq_zero_iff.mp (Nat.succ.inj h)
    exact ⟨L,rfl,eq_of_vertical rest nil,congrArg (L.feature.event :: ·) nil⟩

private theorem coupon_of_empty_read {G : ColoredRibbonSurface C [] []}
    (F : LocalFeature G) (lo : F.read.1 = []) (hi : F.read.2.1 = []) :
    ∃ q, F = .coupon q := by
  cases F with
  | coupon q => exact ⟨q,rfl⟩
  | crossing => dsimp only [LocalFeature.read] at lo; split at lo <;> cases lo
  | minimum p _ =>
    dsimp only [LocalFeature.read] at hi
    by_cases h : 0 < G.surface.direction p.1 * (G.surface.tangent p).1
    · erw [ite_eq_left h] at hi
      cases hi
    · erw [ite_eq_right h] at hi
      cases hi
  | maximum => dsimp only [LocalFeature.read] at lo; split at lo <;> cases lo

/-- The directions of all strata in an arbitrary one-event closed slicing:
the only piece is a single coupon of biarity zero. -/
theorem SlicedProjection.exists_unique_coupon_of_closed_single
    {G : ColoredRibbonSurface C [] []} {D : StandardProjection G} (d : D.SlicedProjection)
    (h : d.slices.events.length = 1) :
    ∃ q : Fin G.surface.coupons, d.slices.events = [.coupon q] ∧
      (∀ r : Fin G.surface.coupons, r = q) ∧ (∀ b, G.surface.arity q b = 0) ∧
      IsEmpty (Fin G.surface.bands) ∧ IsEmpty (Fin G.surface.annuli) := by
  obtain ⟨L,lo,hi,events⟩ := exists_horizontalSlice_of_one d.slices h
  have bot := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp lo).1).2
  have top := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hi).1).2
  obtain ⟨q, feature⟩ := coupon_of_empty_read L.feature bot top
  rw [feature] at events bot top
  have single : d.slices.events = [.coupon q] := events
  have onlyCoupon (e : Event G) (he : e.Occurs) : e = .coupon q := by
    have mem := (d.complete e).mpr he
    rwa [single, List.mem_singleton] at mem
  have unique (r : Fin G.surface.coupons) : r = q := Event.coupon.inj (onlyCoupon (.coupon r) trivial)
  have arity (b : Base) : G.surface.arity q b = 0 := by
    have nil : G.surface.couponBoundary G.bandColor q b = [] := by cases b <;> assumption
    simpa only [RibbonSurface.couponBoundary, List.length_ofFn, List.length_nil] using congrArg List.length nil
  refine ⟨q,single,unique,arity,⟨fun i ↦ ?_⟩,⟨fun a ↦ ?_⟩⟩
  · cases G.surface.ends (i,.bottom) with
    | input j | output j => exact j.elim0
    | coupon r b j => exact (j.cast ((unique r) ▸ arity b)).elim0
  · let r : G.surface.Strand := .inr a
    have seam : G.surface.heightFunction r 0 = G.surface.heightFunction r 1 :=
      congrArg (fun p : Space ↦ p.2.2) (((G.surface.annulus a).periodic (1/2) (by norm_num)).eq.symm)
    obtain ⟨u,hu,crit⟩ := exists_deriv_eq_zero zero_lt_one
      (G.surface.contDiff_projectedCore r).continuous.snd.continuousOn seam
    let p : G.surface.CorePoint := ⟨r,u,hu.1.le,hu.2⟩
    obtain hm | hm := d.generic.critical_extremum p ((G.surface.deriv_heightFunction p).symm.trans crit)
    · cases onlyCoupon (.minimum p) hm
    · cases onlyCoupon (.maximum p) hm

end Turaev94.RibbonGraphs.StandardProjection
