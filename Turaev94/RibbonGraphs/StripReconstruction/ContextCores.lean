/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.RegularBandCores
public import Turaev94.RibbonGraphs.StripReconstruction.ExtremumCores
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets

/-!
# Ordinary strands beside a single event

Away from the participating bands, height parametrizes each ordinary core
over the entire slab. Every other band stays strictly on the same side of
this graph for its entire material interval, even through a critical height.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set Function CategoryTheory
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Participation in a point event uses its core parameters. Participation
in a coupon event uses the actual attachment ports on either base. -/
def Event.usesBand (e : Event G) (b : Fin G.surface.bands) : Prop :=
  match e with
  | .minimum p | .maximum p => p.1 = .inl b
  | .crossing p q => p.1 = .inl b ∨ q.1 = .inl b
  | .coupon q => ∃ a side i, G.surface.ends (b,a) = .coupon q side i

namespace SlicedProjection

variable (d : D.SlicedProjection) {e : Event G} (single : d.slices.events = [e])
  {b : Fin G.surface.bands} (ctx : ¬e.usesBand b)

include d single ctx

private theorem regular_context_height (u : ℝ) (hu : u ∈ Icc 0 1) :
    deriv (G.surface.heightFunction (.inl b)) u ≠ 0 := by
  let p : G.surface.CorePoint := ⟨.inl b,u,hu⟩
  intro zero
  rcases d.generic.critical_extremum p ((G.surface.deriv_heightFunction p).symm.trans zero) with hm | hm
  · have he := (d.complete _).mpr hm
    rw [single,List.mem_singleton] at he
    exact ctx (he ▸ (show (Event.minimum p).usesBand b from rfl))
  · have he := (d.complete _).mpr hm
    rw [single,List.mem_singleton] at he
    exact ctx (he ▸ (show (Event.maximum p).usesBand b from rfl))

private theorem context_end_height (a : Base) : G.surface.heightFunction (.inl b) a.coordinate = 0 ∨
    G.surface.heightFunction (.inl b) a.coordinate = 1 := by
  have mem : (G.surface.band b).param (1/2,a.coordinate) ∈ (G.surface.band b).base a := ⟨1/2,by norm_num,rfl⟩
  rw [G.surface.base_eq] at mem
  cases h : G.surface.ends (b,a) with
  | input i => rw [h] at mem; exact .inl mem.2.2
  | output i => rw [h] at mem; exact .inr mem.2.2
  | coupon q side i =>
    have he := (d.complete (.coupon q)).mpr trivial
    rw [single,List.mem_singleton] at he
    exact (ctx (he ▸ (show (Event.coupon q).usesBand b from ⟨a,side,i,h⟩))).elim

private theorem context_location {q p : G.surface.CorePoint} (bq : q.1 = .inl b)
    (loc : G.surface.location p = G.surface.location q) : p = q := by
  by_contra ne
  rcases lt_or_gt_of_ne (D.separated_depth _ _ ne loc) with lt | gt
  · have he := (d.complete (.crossing p q)).mpr ⟨loc,lt⟩
    rw [single,List.mem_singleton] at he
    exact ctx (he ▸ (show (Event.crossing p q).usesBand b from .inr bq))
  · have he := (d.complete (.crossing q p)).mpr ⟨loc.symm,gt⟩
    rw [single,List.mem_singleton] at he
    exact ctx (he ▸ (show (Event.crossing q p).usesBand b from .inl bq))

/-- A nonparticipating band is a smooth graph over the whole strip. Along
every other band the sign of its horizontal displacement from this graph
is constant, including both material endpoints. -/
theorem exists_separating_context_core :
    ∃ γ : ℝ → Space, ContDiff ℝ ∞ γ ∧
      (∀ u ∈ Icc (0:ℝ) 1, γ (G.surface.heightFunction (.inl b) u) = G.surface.coreCurve (.inl b) u) ∧
      (∀ z ∈ Icc (0:ℝ) 1, (γ z).2.2 = z) ∧
      ∀ j : Fin G.surface.bands, j ≠ b →
        (∀ u ∈ Icc (0:ℝ) 1, (G.surface.coreCurve (.inl j) u).1 < (γ (G.surface.heightFunction (.inl j) u)).1) ∨
        (∀ u ∈ Icc (0:ℝ) 1, (γ (G.surface.heightFunction (.inl j) u)).1 < (G.surface.coreCurve (.inl j) u).1) := by
  let f := G.surface.heightFunction (.inl b)
  obtain ⟨g,sm,left⟩ := G.surface.exists_band_height_inverse b (d.regular_context_height single ctx)
  have inj : InjOn f (Icc 0 1) := left.injOn
  have endNe : f 0 ≠ f 1 := fun h ↦ zero_ne_one (inj ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ h)
  have cs : ContinuousOn f (Icc 0 1) := (G.surface.contDiff_projectedCore (.inl b)).snd.continuous.continuousOn
  have covers {z : ℝ} (hz : z ∈ Icc 0 1) : z ∈ f '' Icc 0 1 := by
    have ends₀ : f 0 = 0 ∨ f 0 = 1 := d.context_end_height single ctx .bottom
    have ends₁ : f 1 = 0 ∨ f 1 = 1 := d.context_end_height single ctx .top
    rcases ends₀ with lo | lo <;> rcases ends₁ with hi | hi
    · exact (endNe (lo.trans hi.symm)).elim
    · exact intermediate_value_Icc zero_le_one cs (by rwa [lo,hi])
    · exact intermediate_value_Icc' zero_le_one cs (by rwa [lo,hi])
    · exact (endNe (lo.trans hi.symm)).elim
  have right {z : ℝ} (hz : z ∈ Icc 0 1) : g z ∈ Icc 0 1 ∧ f (g z) = z := by
    obtain ⟨u,hu,rfl⟩ := covers hz
    rw [show g (f u) = u from left hu]
    exact ⟨hu,rfl⟩
  let γ := G.surface.coreCurve (.inl b) ∘ g
  have smooth : ContDiff ℝ ∞ γ := (G.surface.contDiff_coreCurve _).comp sm
  refine ⟨γ,smooth,fun _ hu ↦ congrArg (G.surface.coreCurve (.inl b)) (left hu),
    fun _ hz ↦ (right hz).2,fun j ne ↦ ?_⟩
  let X (u : ℝ) := (G.surface.coreCurve (.inl j) u).1
  let Y (u : ℝ) := (γ (G.surface.heightFunction (.inl j) u)).1
  have c : Continuous (fun u ↦ X u - Y u) := (G.surface.contDiff_coreCurve (.inl j)).continuous.fst.sub
    (smooth.continuous.fst.comp (G.surface.contDiff_projectedCore (.inl j)).snd.continuous)
  have disj (u : ℝ) (hu : u ∈ Icc 0 1) : X u ≠ Y u := by
    intro eq
    let p : G.surface.CorePoint := ⟨.inl j,u,hu⟩
    let z := G.surface.heightFunction (.inl j) u
    have hz : z ∈ Icc 0 1 := G.surface.in_slab _ (G.surface.core_mem_support p)
    let q : G.surface.CorePoint := ⟨.inl b,g z,(right hz).1⟩
    have he := d.context_location single ctx (q := q) (p := p) rfl (Prod.ext eq (right hz).2.symm)
    exact ne (Sum.inl.inj (congrArg Sigma.fst he))
  rcases lt_or_gt_of_ne (disj 0 ⟨le_rfl,zero_le_one⟩) with lo | hi
  · left
    intro u hu
    by_contra! bad
    obtain ⟨w,hw,zero⟩ := intermediate_value_Icc hu.1 c.continuousOn
      (show 0 ∈ Icc (X 0-Y 0) (X u-Y u) from ⟨sub_nonpos.mpr lo.le,sub_nonneg.mpr bad⟩)
    exact disj w ⟨hw.1,hw.2.trans hu.2⟩ (sub_eq_zero.mp zero)
  · right
    intro u hu
    by_contra! bad
    obtain ⟨w,hw,zero⟩ := intermediate_value_Icc' hu.1 c.continuousOn
      (show 0 ∈ Icc (X u-Y u) (X 0-Y 0) from ⟨sub_nonpos.mpr bad,sub_nonneg.mpr hi.le⟩)
    exact disj w ⟨hw.1,hw.2.trans hu.2⟩ (sub_eq_zero.mp zero)

end SlicedProjection

end Turaev94.RibbonGraphs.StandardProjection
