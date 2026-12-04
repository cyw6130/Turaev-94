/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.BlackboardWrithe
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The link diagram of a designated sliced annulus

Restrict a complete diagram to one annular core and convert turns to radians.
All of its double points, depths, and transverse signs are inherited from the
whole surface. The resulting one-component diagram carries its measured
blackboard framing.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection Set Real Function
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}

/-- Every designated annulus of a completely sliced diagram gives an actual
one-component link diagram with the displayed parametrization and self-writhe. -/
theorem exists_linkDiagram_of_sliced_annulus (d : D.SlicedProjection) (a : Fin G.surface.annuli) :
    ∃ L : FramedLinkDiagram 1, (∀ t, (G.surface.annulus a).param (t,1/2) =
      L.curve 0 (2*π*t)) ∧ L.writhe 0 = annulusWrithe d a ∧ L.framing 0 = L.writhe 0 := by
  let A := G.surface.annulus a
  let c (s : ℝ) := A.param (s,1/2)
  have hc : ContDiff ℝ ∞ c := A.smooth.comp (contDiff_id.prodMk contDiff_const)
  have pc : Periodic c 1 := A.periodic _ (by norm_num)
  let z := picture ∘ c
  have smoothPic : ContDiff ℝ ∞ picture := contDiff_fst.prodMk contDiff_snd.snd
  have hz : ContDiff ℝ ∞ z := smoothPic.comp hc
  have pz : Periodic (deriv z) 1 := fun t ↦ by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → ℝ × ℝ ↦ deriv f t) (funext fun u ↦ congrArg picture (pc u))
  have rz (t : ℝ) : deriv z t ≠ 0 := by
    obtain ⟨u,hu,he⟩ := pz.exists_mem_Ico₀ zero_lt_one t
    exact he ▸ D.regular ⟨.inr a,⟨u,hu⟩⟩
  let θ (t : ℝ) := t/(2*π)
  let e := Complex.equivRealProdCLM.symm
  let plane (t : ℝ) := e (z (θ t))
  let depth (t : ℝ) := -(c (θ t)).2.1
  have hθ : ContDiff ℝ ∞ θ := contDiff_id.div_const _
  have shift (t : ℝ) : θ (t+2*π) = θ t + 1 := by dsimp [θ]; field_simp
  have der (t) : deriv plane t = (2*π)⁻¹ • e (deriv z (θ t)) := by
    have h := (e.hasFDerivAt.comp_hasDerivAt _ ((hz.differentiable (by simp) _).hasDerivAt)).scomp t
      ((hasDerivAt_id t).div_const (2*π))
    simpa [plane,θ,Function.comp_def] using h.deriv
  let L : LinkProjection 1 := {
    plane := fun _ ↦ plane
    depth := fun _ ↦ depth
    smooth_plane := fun _ ↦ e.contDiff.comp (hz.comp hθ)
    smooth_depth := fun _ ↦ ((hc.comp hθ).snd.fst).neg
    periodic_plane := fun _ t ↦ by simp only [plane,z,Function.comp_apply,shift,pc (θ t)]
    periodic_depth := fun _ t ↦ by simp only [depth,shift,pc (θ t)]
    regular := fun _ t ↦ by
      rw [der]
      exact smul_ne_zero (inv_ne_zero two_pi_pos.ne') (fun h ↦ rz _ (e.injective (h.trans e.map_zero.symm))) }
  let point (x : LinkParameter 1) := annulusPoint (G := G) a x.2
  have inj : Injective point := fun {x y} he ↦ Prod.ext (Subsingleton.elim ..) (annulusPoint_injective _ he)
  have spatial (x : LinkParameter 1) : G.surface.coreCurve (.inr a) (angleInTurns x.2) = L.lifted x := by
    change c (θ x.2.val) = ((e (z _)).re,-(-(c _).2.1),(e (z _)).im)
    rw [neg_neg]
    exact Prod.ext rfl (Prod.ext rfl rfl)
  have loc (x : LinkParameter 1) : G.surface.location (point x) = Complex.equivRealProdCLM (L.projected x) := rfl
  have dep (x : LinkParameter 1) : G.surface.depthCoord (point x) = -L.depth x.1 x.2 := by
    exact congrArg (fun p : Space ↦ p.2.1) (spatial x)
  have over (x y : LinkParameter 1) (h : (x,y) ∈ L.crossings) :
      G.surface.Overcrossing (point x) (point y) := by
    refine ⟨(loc x).trans ((congrArg Complex.equivRealProdCLM h.1).trans (loc y).symm),?_⟩
    rw [dep,dep]
    exact neg_lt_neg h.2
  let det (x y : LinkParameter 1) := pictureArea (G.surface.tangent (point x)) (G.surface.tangent (point y))
  have tan (x y : LinkParameter 1) : L.tangentDet x y = (2*π)⁻¹^2 * det x y := by
    change (deriv plane x.2.val).re * (deriv plane y.2.val).im -
      (deriv plane x.2.val).im * (deriv plane y.2.val).re = _
    rw [der,der]
    simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero]
    change ((2*π)⁻¹ * (deriv z (θ x.2.val)).1) * ((2*π)⁻¹ * (deriv z (θ y.2.val)).2) -
      ((2*π)⁻¹ * (deriv z (θ x.2.val)).2) * ((2*π)⁻¹ * (deriv z (θ y.2.val)).1) =
      (2*π)⁻¹^2 * ((deriv z (θ x.2.val)).1 * (deriv z (θ y.2.val)).2 -
        (deriv z (θ x.2.val)).2 * (deriv z (θ y.2.val)).1)
    ring
  let T : FramedLinkDiagram 1 := {
    toLinkProjection := L
    embedded := fun {x y} eq ↦ by
      apply Prod.ext (Subsingleton.elim ..)
      apply angleInTurns.injective
      apply Subtype.ext
      exact congrArg Prod.fst (A.embedding
        ⟨(angleInTurns x.2).property,show (1/2 : ℝ) ∈ Icc 0 1 by norm_num⟩
        ⟨(angleInTurns y.2).property,show (1/2 : ℝ) ∈ Icc 0 1 by norm_num⟩
        ((spatial x).trans (eq.trans (spatial y).symm)))
    double_points := fun x y w hxy h₁ h₂ ↦ by
      have loc₁ : G.surface.location (point x) = G.surface.location (point y) := by rw [loc,loc,h₁]
      have loc₂ : G.surface.location (point w) = G.surface.location (point x) := by rw [loc,loc,h₂]
      rcases (D.separated_depth _ _ (inj.ne hxy) loc₁).lt_or_gt with lt | gt
      · exact (D.double_points _ _ _ ⟨loc₁,lt⟩ loc₂).imp (fun he ↦ inj he) (fun he ↦ inj he)
      · exact ((D.double_points _ _ _ ⟨loc₁.symm,gt⟩ (loc₂.trans loc₁)).imp (fun he ↦ inj he) (fun he ↦ inj he)).symm
    transverse := fun p hp ↦ tan p.1 p.2 ▸ mul_ne_zero (by positivity) (D.transverse _ _ (over _ _ hp))
    finite_crossings := by
      let ev (p : LinkParameter 1 × LinkParameter 1) : Event G := .crossing (point p.1) (point p.2)
      have hi : Injective ev := fun _ _ he ↦ Prod.ext (inj (Event.crossing.inj he).1) (inj (Event.crossing.inj he).2)
      exact (d.generic.finite.preimage hi.injOn).subset fun p hp ↦ over p.1 p.2 hp
    framing := fun _ ↦ annulusWrithe d a }
  have core (t) : A.param (t,1/2) = T.curve 0 (2*π*t) := by
    have atT : θ (2*π*t) = t := by dsimp [θ]; field_simp
    change c t = ((e (z (θ _))).re,-(-(c (θ _)).2.1),(e (z (θ _))).im)
    rw [atT,neg_neg]
    rfl
  have wr := annulusWrithe_eq_writhe_of_core a T 0 core d
  exact ⟨T,core,wr.symm,wr⟩

end Turaev94.KirbyCalculus
