/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CollarTangents
public import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Directed cores at the boundary planes

A boundary slot selects one band end. Its core point lies in the slot's standard
interval. The sign of its height velocity depends on which end of the parameter
interval maps to which boundary plane.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology

/-- Select the datum at the lower or upper boundary plane. -/
def Base.select {α : Type*} (e : Base) (lower upper : α) : α :=
  match e with
  | .bottom => lower
  | .top => upper

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

/-- The free port in slot `i` on the indicated plane. -/
def freePort (side : Base) : Fin (side.select k l) → Port k l G.coupons G.arity :=
  match side with
  | .bottom => Port.input
  | .top => Port.output

/-- The core endpoint at a marked end of a band. -/
noncomputable def endCorePoint (a : Fin G.bands × Base) : G.CorePoint :=
  ⟨.inl a.1, a.2.coordinate, by cases a.2 <;> norm_num [coreDomain, Base.coordinate]⟩

/-- The core endpoint in a boundary slot. -/
noncomputable def freeCorePoint (side : Base) (i : Fin (side.select k l)) : G.CorePoint :=
  G.endCorePoint (G.ends.symm (G.freePort side i))

theorem freeCorePoint_mem_standardInterval (side : Base) (i : Fin (side.select k l)) :
    let p := G.freeCorePoint side i
    G.coreCurve p.1 p.2 ∈ standardInterval i side.coordinate := by
  let a := G.ends.symm (G.freePort side i)
  have hb : G.coreCurve (G.endCorePoint a).1 (G.endCorePoint a).2 ∈ (G.band a.1).base a.2 :=
    ⟨1/2, by norm_num, rfl⟩
  rw [G.base_eq, show G.ends (a.1,a.2) = G.freePort side i from G.ends.apply_symm_apply _] at hb
  cases side <;> exact hb

/-- Every core point on a boundary plane is the endpoint at one of its free ports. -/
theorem exists_freeCorePoint_eq_of_height_eq (side : Base) (p : G.CorePoint)
    (hz : (G.location p).2 = side.coordinate) : ∃ i, G.freeCorePoint side i = p := by
  obtain ⟨b | a,u⟩ := p
  · have hu : u.val ∈ Icc (0 : ℝ) 1 := u.property
    have notInterior : u.val ∉ Ioo (0 : ℝ) 1 := by
      intro h
      have h' := G.core_height_interior (p := ⟨.inl b,u⟩) h
      change (G.location ⟨.inl b,u⟩).2 ∈ Ioo 0 1 at h'
      rw [hz] at h'
      cases side <;> simp [Base.coordinate] at h'
    obtain ⟨e,he⟩ : ∃ e : Base, u.val = e.coordinate := by
      by_cases h : u.val = 0
      · exact ⟨.bottom,h⟩
      · exact ⟨.top,hu.2.eq_of_not_lt (fun h' ↦ notInterior ⟨hu.1.lt_of_ne (Ne.symm h),h'⟩)⟩
    have hp : G.endCorePoint (b,e) = ⟨.inl b,u⟩ := congrArg (Sigma.mk _) (Subtype.ext he.symm)
    have mem : G.coreCurve (.inl b) u ∈ (G.band b).base e :=
      ⟨1/2, by norm_num, congrArg (fun v ↦ (G.band b).param (1/2,v)) he.symm⟩
    cases hport : G.ends (b,e) with
    | input i =>
      rw [G.base_eq, hport] at mem
      cases side with
      | bottom => exact ⟨i, (congrArg G.endCorePoint (G.ends.symm_apply_eq.mpr hport.symm)).trans hp⟩
      | top => exact (zero_ne_one (mem.2.2.symm.trans hz)).elim
    | output j =>
      rw [G.base_eq, hport] at mem
      cases side with
      | top => exact ⟨j, (congrArg G.endCorePoint (G.ends.symm_apply_eq.mpr hport.symm)).trans hp⟩
      | bottom => exact (one_ne_zero (mem.2.2.symm.trans hz)).elim
    | coupon q side' i =>
      have hc := G.coupon_interior q ((G.band_coupon b q _).mpr ⟨e,side',i,hport,mem⟩).2
      change (G.location ⟨.inl b,u⟩).2 ∈ Ioo 0 1 at hc
      rw [hz] at hc
      cases side <;> simp [Base.coordinate] at hc
  · have hi := G.core_height_interior (p := ⟨.inr a,u⟩) trivial
    change (G.location ⟨.inr a,u⟩).2 ∈ Ioo 0 1 at hi
    rw [hz] at hi
    cases side <;> simp [Base.coordinate] at hi

private theorem deriv_pos_iff_end_eq {f : ℝ → ℝ} (e side : Base)
    (hf : DifferentiableAt ℝ f e.coordinate) (reg : deriv f e.coordinate ≠ 0)
    (maps : MapsTo f (Icc 0 1) (Icc 0 1)) (he : f e.coordinate = side.coordinate) :
    0 < deriv f e.coordinate ↔ e = side := by
  have slope := hasDerivAt_iff_tendsto_slope_left_right.mp hf.hasDerivAt
  cases e <;> cases side
  · apply iff_of_true _ rfl
    apply lt_of_le_of_ne _ reg.symm
    apply ge_of_tendsto slope.2
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with u hu
    exact (slope_nonneg_iff_of_le hu.1.le).mpr (by rw [he]; exact (maps ⟨hu.1.le, hu.2.le⟩).1)
  · apply iff_of_false _ (by decide)
    apply not_lt_of_ge
    apply le_of_tendsto slope.2
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with u hu
    exact (slope_nonpos_iff_of_le hu.1.le).mpr (by rw [he]; exact (maps ⟨hu.1.le, hu.2.le⟩).2)
  · apply iff_of_false _ (by decide)
    apply not_lt_of_ge
    apply le_of_tendsto slope.1
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu
    rw [slope_comm]
    exact (slope_nonpos_iff_of_le hu.2.le).mpr (by rw [he]; exact (maps ⟨hu.1.le, hu.2.le⟩).1)
  · apply iff_of_true _ rfl
    apply lt_of_le_of_ne _ reg.symm
    apply ge_of_tendsto slope.1
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu
    rw [slope_comm]
    exact (slope_nonneg_iff_of_le hu.2.le).mpr (by rw [he]; exact (maps ⟨hu.1.le, hu.2.le⟩).2)

/-- At a free end the height velocity is positive exactly when the lower parameter end
meets the lower plane or the upper parameter end meets the upper plane. -/
theorem freeCorePoint_tangent (side : Base) (i : Fin (side.select k l)) :
    let p := G.freeCorePoint side i
    (G.tangent p).2 ≠ 0 ∧ (0 < (G.tangent p).2 ↔ (G.ends.symm (G.freePort side i)).2 = side) := by
  let a := G.ends.symm (G.freePort side i)
  let f := G.heightFunction (.inl a.1)
  have port : G.ends (a.1,a.2) = G.freePort side i := G.ends.apply_symm_apply _
  have reg : deriv f a.2.coordinate ≠ 0 := by
    apply G.deriv_heightFunction_ne_zero_of_free
    cases side with
    | bottom => exact Or.inl ⟨i,port⟩
    | top => exact Or.inr ⟨i,port⟩
  have maps : MapsTo f (Icc 0 1) (Icc 0 1) := fun u hu ↦ G.in_slab _
    (G.core_mem_support ⟨.inl a.1,u,hu⟩)
  have he : f a.2.coordinate = side.coordinate := (G.freeCorePoint_mem_standardInterval side i).2.2
  dsimp only
  rw [← G.deriv_heightFunction]
  exact ⟨reg, deriv_pos_iff_end_eq a.2 side
    ((G.contDiff_projectedCore _).snd.differentiable (by decide) _) reg maps he⟩

end RibbonSurface

end Turaev94.RibbonGraphs
