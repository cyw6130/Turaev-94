/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Interior points of an embedded rectangle

Projecting along a linear complement to the tangent plane gives a smooth
coordinate inverse near each point of the closed square. Compactness and
injectivity ensure the inverse applies to every nearby point of the patch,
including at edges and corners.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function Filter
open scoped Topology ContDiff

/-- Smooth ambient coordinates for an embedded rectangle, with the inverse identities
on the relative neighborhood of any point of its closed support. -/
theorem Rectangle.exists_coordinate_inverse (P : Rectangle) (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    ∃ g : Space → ℝ × ℝ, ContDiffAt ℝ ∞ g (P.param p) ∧ g (P.param p) = p ∧
      ∀ᶠ x in 𝓝[P.support] (P.param p), g x ∈ unitSquare ∧ P.param (g x) = x := by
  obtain ⟨A,hA⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (P.immersion p hp)
  let f := A ∘ P.param
  have sf : ContDiff ℝ ∞ f := A.contDiff.comp P.smooth
  have df : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : _ ≃L[ℝ] _).toContinuousLinearMap p := by
    have T : A.comp (fderiv ℝ P.param p) = (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toContinuousLinearMap := DFunLike.ext _ _ hA
    exact T ▸ A.hasFDerivAt.comp p ((P.smooth.differentiable (by decide)) p).hasFDerivAt
  let inv := sf.contDiffAt.localInverse df (by decide)
  have good : ∀ᶠ u in 𝓝 p, inv (f u) = u :=
    (sf.contDiffAt.hasStrictFDerivAt df (by decide)).eventually_left_inverse
  obtain ⟨U,hU,oU,pU⟩ := mem_nhds_iff.mp good
  let bad := P.param '' (unitSquare \ U)
  have closed : IsClosed bad := (((isCompact_Icc.prod isCompact_Icc).diff oU).image P.smooth.continuous).isClosed
  have outside : P.param p ∉ bad := by
    rintro ⟨u,hu,he⟩
    exact hu.2 ((P.embedding hu.1 hp he).symm ▸ pU)
  refine ⟨inv ∘ A,(show ContDiffAt ℝ ∞ inv (A (P.param p)) from sf.contDiffAt.to_localInverse df (by decide)).comp (P.param p) A.contDiff.contDiffAt,
    good.self_of_nhds,?_⟩
  have avoid : ∀ᶠ x in 𝓝 (P.param p), x ∉ bad := closed.isOpen_compl.mem_nhds outside
  filter_upwards [avoid.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hs
  obtain ⟨u,hu,rfl⟩ := hs
  have uU : u ∈ U := by by_contra h; exact hx ⟨u,⟨hu,h⟩,rfl⟩
  change inv (f u) ∈ unitSquare ∧ P.param (inv (f u)) = P.param u
  rw [show inv (f u) = u from hU uU]
  exact ⟨hu,rfl⟩

/-- A full open chart contained locally in another rectangular patch lands in its parameter interior. -/
theorem Rectangle.interior_of_local_inclusion (P Q : Rectangle) {p q : ℝ × ℝ}
    (hp : p ∈ interior unitSquare) (hq : q ∈ unitSquare) (eq : P.param p = Q.param q)
    (inc : ∀ᶠ x in 𝓝 p, P.param x ∈ Q.support) : q ∈ interior unitSquare := by
  obtain ⟨g,hg,ge,inverse⟩ := Q.exists_coordinate_inverse q hq
  let f := g ∘ P.param
  have smooth : ContDiffAt ℝ ∞ f p := (eq.symm ▸ hg).comp p P.smooth.contDiffAt
  have fp : f p = q := (congrArg g eq).trans ge
  have tend : Tendsto P.param (𝓝 p) (𝓝[Q.support] (Q.param q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨eq ▸ P.smooth.continuous.continuousAt,inc⟩
  have near :=  tend.eventually inverse
  have eq' : Q.param ∘ f =ᶠ[𝓝 p] P.param := near.mono fun _ h ↦ h.2
  have deriv_eq := eq'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p (Q.smooth.differentiable (by decide) _) (smooth.differentiableAt (by decide))] at deriv_eq
  have inj : Injective (fderiv ℝ f p) := by
    intro x y he
    apply P.immersion p (interior_subset hp)
    rw [← deriv_eq]
    exact congrArg (fderiv ℝ Q.param (f p)) he
  let D := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f p).toLinearMap inj).toContinuousLinearEquiv
  have df : HasFDerivAt f D.toContinuousLinearMap p := (smooth.differentiableAt (by decide)).hasFDerivAt
  have openmap := (smooth.hasStrictFDerivAt df (by decide)).map_nhds_eq_of_equiv
  apply mem_interior_iff_mem_nhds.mpr
  rw [← fp,← openmap]
  exact near.mono fun _ h ↦ h.1

/-- Two charts of the same local support agree about which points lie in the parameter interior. -/
theorem Rectangle.interior_iff_of_support_germ (P Q : Rectangle) {p q : ℝ × ℝ}
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) (eq : P.param p = Q.param q)
    (germ : ∀ᶠ z in 𝓝 (P.param p), z ∈ P.support ↔ z ∈ Q.support) :
    p ∈ interior unitSquare ↔ q ∈ interior unitSquare := by
  constructor
  · intro h
    apply P.interior_of_local_inclusion Q h hq eq
    filter_upwards [P.smooth.continuous.continuousAt.tendsto.eventually germ,mem_interior_iff_mem_nhds.mp h] with z hz hs
    exact hz.mp (mem_image_of_mem _ hs)
  · intro h
    apply Q.interior_of_local_inclusion P h hp eq.symm
    rw [eq] at germ
    filter_upwards [Q.smooth.continuous.continuousAt.tendsto.eventually germ,mem_interior_iff_mem_nhds.mp h] with z hz hs
    exact hz.mpr (mem_image_of_mem _ hs)

end Turaev94.RibbonGraphs

