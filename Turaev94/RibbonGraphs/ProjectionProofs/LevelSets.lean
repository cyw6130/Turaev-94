/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort

/-!
# Finite horizontal cuts of generic diagrams

Rolle's theorem separates two visits of a strand to the same height by a critical
parameter. The finite set of extremum events thus bounds the size of every level,
including a critical level and the half-open angular domain of an annulus.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set
open scoped ContDiff

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

theorem contDiff_projectedCore (r : G.Strand) : ContDiff ℝ ∞ (G.projectedCore r) := by
  have h : ContDiff ℝ ∞ picture := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  apply h.comp
  cases r with
  | inl b => exact (G.band b).smooth.comp (contDiff_const.prodMk contDiff_id)
  | inr a => exact (G.annulus a).smooth.comp (contDiff_id.prodMk contDiff_const)

/-- The vertical component of the projected velocity is the derivative of height. -/
theorem deriv_heightFunction (p : G.CorePoint) :
    deriv (G.heightFunction p.1) p.2.val = (G.tangent p).2 :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val
    (((G.contDiff_projectedCore p.1).differentiable (by decide)) p.2.val).hasDerivAt).deriv

theorem ordConnected_coreDomain (r : G.Strand) : OrdConnected (G.coreDomain r) := by
  cases r <;> first | exact ordConnected_Icc | exact ordConnected_Ico

end RibbonSurface

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Each horizontal tangent contributes a minimum or maximum to the event set. -/
theorem IsGeneric.finite_critical_points (h : D.IsGeneric) :
    {p : G.surface.CorePoint | (G.surface.tangent p).2 = 0}.Finite := by
  have hmin : {p : G.surface.CorePoint | (Event.minimum p).Occurs}.Finite :=
    h.finite.preimage (f := Event.minimum) (fun _ _ _ _ e ↦ Event.minimum.inj e)
  have hmax : {p : G.surface.CorePoint | (Event.maximum p).Occurs}.Finite :=
    h.finite.preimage (f := Event.maximum) (fun _ _ _ _ e ↦ Event.maximum.inj e)
  exact (hmin.union hmax).subset (fun p hp ↦ h.critical_extremum p hp)

/-- Two visits of a single strand to the same level enclose a horizontal tangent. -/
private theorem exists_critical_between (r : G.surface.Strand)
    {x y : {v : ℝ // v ∈ G.surface.coreDomain r}} (hlt : x.val < y.val)
    (he : G.surface.heightFunction r x = G.surface.heightFunction r y) :
    ∃ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 ∧
      p.1 = r ∧ x.val < p.2.val ∧ p.2.val < y.val := by
  obtain ⟨u, hu, hd⟩ := exists_deriv_eq_zero hlt
    (G.surface.contDiff_projectedCore r).continuous.snd.continuousOn he
  have hr := (G.surface.ordConnected_coreDomain r).out x.property y.property
    (show u ∈ Icc x.val y.val from ⟨hu.1.le, hu.2.le⟩)
  let p : G.surface.CorePoint := ⟨r, u, hr⟩
  exact ⟨p, (G.surface.deriv_heightFunction p).symm.trans hd, rfl, hu⟩

/-- Each height has finitely many preimages on the disjoint union of the cores. -/
theorem IsGeneric.finite_level (h : D.IsGeneric) (z : ℝ) :
    {p : G.surface.CorePoint | (G.surface.location p).2 = z}.Finite := by
  let K := {p : G.surface.CorePoint | (G.surface.tangent p).2 = 0}
  have : Finite K := h.finite_critical_points.to_subtype
  let before (p : G.surface.CorePoint) : Set K := {c | c.val.1 = p.1 ∧ c.val.2.val < p.2.val}
  let code (p : G.surface.CorePoint) := (p.1, before p)
  apply Set.Finite.of_injOn (f := code) (t := univ) (fun _ _ ↦ mem_univ _)
    _ Set.finite_univ
  rintro ⟨r, x⟩ hx ⟨r', y⟩ hy he
  obtain rfl : r = r' := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  have hz : G.surface.heightFunction r x = G.surface.heightFunction r y := hx.trans hy.symm
  have separates {a b : {v : ℝ // v ∈ G.surface.coreDomain r}} (hab : a.val < b.val)
      (hh : G.surface.heightFunction r a = G.surface.heightFunction r b) :
      before ⟨r, a⟩ ≠ before ⟨r, b⟩ := by
    obtain ⟨p, hp, hr, ha, hb⟩ := exists_critical_between r hab hh
    let c : K := ⟨p, hp⟩
    intro eq
    have hc : c ∈ before ⟨r, a⟩ := eq ▸ (show c ∈ before ⟨r, b⟩ from ⟨hr, hb⟩)
    exact ha.asymm hc.2
  obtain hlt | heq | hgt := lt_trichotomy x.val y.val
  · exact (separates hlt hz hb).elim
  · exact congrArg (Sigma.mk r) (Subtype.ext heq)
  · exact (separates hgt hz.symm hb.symm).elim

/-- A regular portion of a level whose points have distinct abscissae admits its
complete left-to-right enumeration. -/
theorem IsGeneric.nonempty_cutContext (h : D.IsGeneric) (z : ℝ) (R : Set ℝ)
    (reg : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
      (G.surface.location p).1 ∈ R → (G.surface.tangent p).2 ≠ 0)
    (inj : Set.InjOn (fun p ↦ (G.surface.location p).1)
      {p | (G.surface.location p).2 = z ∧ (G.surface.location p).1 ∈ R}) :
    Nonempty (CutContext G z R) := by
  classical
  let F := {p : G.surface.CorePoint | (G.surface.location p).2 = z ∧
    (G.surface.location p).1 ∈ R}
  have hF : F.Finite := (h.finite_level z).subset fun _ hp ↦ hp.1
  let : Fintype F := hF.fintype
  let : LinearOrder F := LinearOrder.lift' (fun p : F ↦ (G.surface.location p.val).1)
    (fun p q he ↦ Subtype.ext (inj p.property q.property he))
  let points := (Finset.univ : Finset F).sort
  have mem (p : G.surface.CorePoint) : p ∈ points.map Subtype.val ↔ p ∈ F := by
    constructor
    · rintro hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact q.property
    · intro hp
      exact List.mem_map.mpr ⟨⟨p, hp⟩, (Finset.mem_sort _).mpr (Finset.mem_univ _), rfl⟩
  exact ⟨{
    points := points.map Subtype.val
    complete := mem
    ordered := List.pairwise_map.mpr (Finset.univ.sortedLT_sort.pairwise)
    regular := fun p hp ↦ reg p ((mem p).mp hp).1 ((mem p).mp hp).2 }⟩

end StandardProjection

end Turaev94.RibbonGraphs
