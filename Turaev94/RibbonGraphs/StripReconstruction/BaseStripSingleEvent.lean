/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.BaseStripPlanarBands
public import Turaev94.RibbonGraphs.StripReconstruction.ExtremumCores
public import Turaev94.RibbonGraphs.StripReconstruction.RegularBandCores
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets

/-!
# Participating bands in a single-event strip

A crossing or coupon leaves every band height regular, including on the
participating bands. At a crossing the two parameters belong to different
bands. Without a crossing or a coupon, global planarization applies to the
full surface on both sides of the unique extremal height.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.SlicedProjection

open Set Function CategoryTheory
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
  (d : D.SlicedProjection) {e : Event G}

/-- In a singleton slicing the coupon count is exactly the contribution of its event. -/
theorem coupons_eq_of_single_event (single : d.slices.events = [e]) :
    G.surface.coupons = (match e with | .coupon _ => 1 | _ => 0) := by
  have only (q : Fin G.surface.coupons) : Event.coupon q = e :=
    List.mem_singleton.mp (single ▸ (d.complete (.coupon q)).mpr trivial)
  cases e with
  | coupon q =>
    change G.surface.coupons = 1
    have positive := q.isLt
    apply le_antisymm _ (by omega)
    by_contra! gt
    have h := (Event.coupon.inj (only ⟨0,by omega⟩)).trans (Event.coupon.inj (only ⟨1,gt⟩)).symm
    exact zero_ne_one (congrArg Fin.val h)
  | crossing => exact Nat.eq_zero_of_not_pos fun h ↦ by cases only ⟨0,h⟩
  | minimum => exact Nat.eq_zero_of_not_pos fun h ↦ by cases only ⟨0,h⟩
  | maximum => exact Nat.eq_zero_of_not_pos fun h ↦ by cases only ⟨0,h⟩

/-- In the absence of extremum events, physical height has a smooth inverse
on the whole material interval of each band, including the bands meeting a coupon. -/
theorem exists_band_height_inverses_of_no_extrema
    (minima : ∀ p, Event.minimum p ∉ d.slices.events) (maxima : ∀ p, Event.maximum p ∉ d.slices.events) :
    ∀ b, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ LeftInvOn g (G.surface.heightFunction (.inl b)) (Icc 0 1) := by
  intro b
  apply G.surface.exists_band_height_inverse b
  intro u hu eq
  let p : G.surface.CorePoint := ⟨.inl b,u,hu⟩
  rcases d.generic.critical_extremum p ((G.surface.deriv_heightFunction p).symm.trans eq) with h | h
  · exact minima p ((d.complete _).mpr h)
  · exact maxima p ((d.complete _).mpr h)

/-- The overpass and underpass of a lone crossing belong to distinct open
bands. Each one admits physical height as a smooth coordinate. -/
theorem distinct_bands_of_single_crossing {p q : G.surface.CorePoint}
    (single : d.slices.events = [.crossing p q]) :
    ∃ i j : Fin G.surface.bands, i ≠ j ∧ p.1 = .inl i ∧ q.1 = .inl j ∧
      ∀ b, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ LeftInvOn g (G.surface.heightFunction (.inl b)) (Icc 0 1) := by
  have occurs : G.surface.Overcrossing p q := (d.complete (.crossing p q)).mp (by simp [single])
  have all := d.exists_band_height_inverses_of_no_extrema (by simp [single]) (by simp [single])
  let : IsEmpty (Fin G.surface.annuli) := (d.annuli_eq_zero_of_length_le_one (by simp [single])) ▸ Fin.isEmpty
  obtain ⟨i|a,u⟩ := p
  · obtain ⟨j|a,v⟩ := q
    · refine ⟨i,j,?_,rfl,rfl,all⟩
      rintro rfl
      obtain ⟨g,_,inv⟩ := all i
      have height := congrArg Prod.snd occurs.1
      have uv : u = v := Subtype.ext (inv.injOn u.property v.property height)
      subst v
      exact occurs.2.false
    · exact isEmptyElim a
  · exact isEmptyElim a

/-- With a unique minimum or maximum, the entire positive-width ribbon
surface has a planar representative with the original evaluation problem. -/
theorem exists_planar_of_single_extremum {p : G.surface.CorePoint}
    (single : d.slices.events = [.minimum p] ∨ d.slices.events = [.maximum p]) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H) (v : E.SlicedProjection),
      v.realization = d.realization ∧ v.readWord = d.readWord ∧ ∀ x ∈ H.surface.support, x.2.1 = 0 := by
  have noCross (u v : G.surface.CorePoint) : ¬G.surface.Overcrossing u v := by
    intro h
    have he := (d.complete (.crossing u v)).mpr h
    rcases single with min | max <;> simp_all
  apply d.exists_planar_of_injective_location
  · rcases single with h | h <;> exact d.coupons_eq_of_single_event h
  · apply d.annuli_eq_zero_of_length_le_one
    rcases single with h | h <;> simp [h]
  · intro u v loc
    by_contra ne
    rcases lt_or_gt_of_ne (D.separated_depth u v ne loc) with h | h
    · exact noCross u v ⟨loc,h⟩
    · exact noCross v u ⟨loc.symm,h⟩

end Turaev94.RibbonGraphs.StandardProjection.SlicedProjection
