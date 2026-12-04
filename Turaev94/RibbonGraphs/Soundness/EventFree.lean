/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.RegularCuts
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Event-free sliced ribbon graphs

Every annular core has a horizontal tangent by Rolle's theorem on its
fundamental interval. With no events, only bands can occur, and height
parametrizes each of their cores monotonically from one boundary plane to
the other. In particular the event-free graph on empty boundaries represents
the empty identity.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

namespace SlicedProjection

variable (d : D.SlicedProjection) (hn : d.slices.events = [])

include d hn

theorem not_occurs_of_events_eq_nil (e : Event G) : ¬e.Occurs := by
  intro he
  exact List.not_mem_nil (hn ▸ (d.complete e).mpr he)

theorem coupons_eq_zero_of_events_eq_nil : G.surface.coupons = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  exact d.not_occurs_of_events_eq_nil hn (.coupon ⟨0, hp⟩) trivial

private theorem regular_of_events_eq_nil (p : G.surface.CorePoint) :
    (G.surface.tangent p).2 ≠ 0 :=
  d.generic.regular_of_no_event_at_height
    (fun e he ↦ (d.not_occurs_of_events_eq_nil hn e he).elim) p rfl

theorem annuli_eq_zero_of_events_eq_nil : G.surface.annuli = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  let a : Fin G.surface.annuli := ⟨0, hp⟩
  let r : G.surface.Strand := .inr a
  have seam : G.surface.heightFunction r 0 = G.surface.heightFunction r 1 :=
    congrArg (fun p : Space ↦ p.2.2)
      (((G.surface.annulus a).periodic (1/2) (by norm_num)).eq.symm)
  obtain ⟨u, hu, crit⟩ := exists_deriv_eq_zero zero_lt_one
    (G.surface.contDiff_projectedCore r).continuous.snd.continuousOn seam
  let p : G.surface.CorePoint := ⟨r, u, hu.1.le, hu.2⟩
  exact d.regular_of_events_eq_nil hn p ((G.surface.deriv_heightFunction p).symm.trans crit)

/-- A band in an event-free diagram visits a given level at most once. -/
theorem height_injOn_of_events_eq_nil (b : Fin G.surface.bands) :
    InjOn (G.surface.heightFunction (.inl b)) (Icc 0 1) := by
  have distinct {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hlt : x < y)
      (eq : G.surface.heightFunction (.inl b) x = G.surface.heightFunction (.inl b) y) :
      False := by
    obtain ⟨u, hu, crit⟩ := exists_deriv_eq_zero hlt
      (G.surface.contDiff_projectedCore (.inl b)).continuous.snd.continuousOn eq
    let p : G.surface.CorePoint := ⟨.inl b, u, hx.1.trans hu.1.le, hu.2.le.trans hy.2⟩
    exact d.regular_of_events_eq_nil hn p ((G.surface.deriv_heightFunction p).symm.trans crit)
  intro x hx y hy eq
  rcases lt_trichotomy x y with h | h | h
  · exact (distinct hx hy h eq).elim
  · exact h
  · exact (distinct hy hx h eq.symm).elim

theorem monotone_height_of_events_eq_nil (b : Fin G.surface.bands) :
    StrictMonoOn (G.surface.heightFunction (.inl b)) (Icc 0 1) ∨
      StrictAntiOn (G.surface.heightFunction (.inl b)) (Icc 0 1) :=
  ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one
    (G.surface.contDiff_projectedCore (.inl b)).continuous.snd.continuousOn
    (d.height_injOn_of_events_eq_nil hn b)

private theorem band_end_height (b : Fin G.surface.bands) (e : Base) :
    G.surface.heightFunction (.inl b) e.coordinate = 0 ∨
      G.surface.heightFunction (.inl b) e.coordinate = 1 := by
  have mem : (G.surface.band b).param (1/2, e.coordinate) ∈ (G.surface.band b).base e :=
    ⟨1/2, by norm_num, rfl⟩
  rw [G.surface.base_eq] at mem
  cases h : G.surface.ends (b, e) with
  | input i => rw [h] at mem; exact Or.inl mem.2.2
  | output i => rw [h] at mem; exact Or.inr mem.2.2
  | coupon q side i =>
    exact (d.not_occurs_of_events_eq_nil hn (.coupon q) trivial).elim

/-- Every band has one core point at each slab height, including the two ends. -/
theorem existsUnique_height_of_events_eq_nil (b : Fin G.surface.bands) {z : ℝ}
    (hz : z ∈ Icc 0 1) :
    ∃! u : Icc (0 : ℝ) 1, G.surface.heightFunction (.inl b) u = z := by
  let f := G.surface.heightFunction (.inl b)
  have hinj := d.height_injOn_of_events_eq_nil hn b
  have ne : f 0 ≠ f 1 := fun h ↦ zero_ne_one
    (hinj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  have cont : ContinuousOn f (Icc 0 1) :=
    (G.surface.contDiff_projectedCore (.inl b)).continuous.snd.continuousOn
  have ends₀ : f 0 = 0 ∨ f 0 = 1 := d.band_end_height hn b .bottom
  have ends₁ : f 1 = 0 ∨ f 1 = 1 := d.band_end_height hn b .top
  have hit : z ∈ f '' Icc 0 1 := by
    rcases ends₀ with h₀ | h₀ <;> rcases ends₁ with h₁ | h₁
    · exact (ne (h₀.trans h₁.symm)).elim
    · exact intermediate_value_Icc zero_le_one cont (by rwa [h₀, h₁])
    · exact intermediate_value_Icc' zero_le_one cont (by rwa [h₁, h₀])
    · exact (ne (h₀.trans h₁.symm)).elim
  obtain ⟨u, hu, he⟩ := hit
  exact ⟨⟨u, hu⟩, he, fun v hv ↦ Subtype.ext (hinj v.property hu (hv.trans he.symm))⟩

omit d hn

variable {K : ColoredRibbonSurface C [] []} {P : StandardProjection K}

/-- With empty boundaries an event-free complete slicing has the empty realization. -/
theorem realization_eq_empty_of_events_eq_nil (k : P.SlicedProjection) (hk : k.slices.events = []) :
    k.realization = (verticalTangle ([] : List (SignedColor C))).val.isotopyClass := by
  let : IsEmpty (Fin K.surface.coupons) := k.coupons_eq_zero_of_events_eq_nil hk ▸ Fin.isEmpty
  let : IsEmpty (Fin K.surface.annuli) := k.annuli_eq_zero_of_events_eq_nil hk ▸ Fin.isEmpty
  let : IsEmpty (Fin K.surface.bands) := ⟨fun b ↦ by
    cases K.surface.ends (b, .bottom) with
    | input i | output i => exact i.elim0
    | coupon q _ _ => exact isEmptyElim q⟩
  apply AmbientIsotopic.isotopyClass_eq
  refine ⟨AmbientIsotopy.refl, ⟨{
    bands := Equiv.equivOfIsEmpty _ (Fin 0)
    annuli := Equiv.equivOfIsEmpty _ (Fin 0)
    coupons := Equiv.equivOfIsEmpty _ (Fin 0)
    band_surface := isEmptyElim
    band_bases := isEmptyElim
    band_color := isEmptyElim
    annulus_surface := isEmptyElim
    annulus_direction := isEmptyElim
    annulus_color := isEmptyElim
    coupon_surface := isEmptyElim
    coupon_bases := isEmptyElim
    coupon_attachments := isEmptyElim
    coupon_boundary := isEmptyElim
    coupon_color := isEmptyElim }⟩⟩

end SlicedProjection

end Turaev94.RibbonGraphs.StandardProjection
