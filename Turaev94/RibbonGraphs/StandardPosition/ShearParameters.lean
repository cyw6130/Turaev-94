/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseBranches
public import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding

/-!
# Generic shear parameters with a localized depth coordinate

The horizontal perturbation uses an auxiliary depth equal to the actual depth
near critical points and on initially coincident branches. This gives independent
displacements at equal-height coincidences while allowing the displacement to
vanish identically on the protected columns.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Filter MeasureTheory Set
open scoped ContDiff Topology

private theorem ae_shear_vel {c : ℝ → Space} {u : ℝ} (hc : DifferentiableAt ℝ c u)
    (hi : (c u).2.2 ∈ Ioo (0 : ℝ) 1) (hz : deriv (fun w ↦ (c w).2.2) u = 0)
    (hv : deriv (fun w ↦ (c w).1) u ≠ 0 ∨ deriv (fun w ↦ (c w).2.1) u ≠ 0) :
    ∀ᵐ a : ℝ × ℝ, deriv (DepthShear.project a c) u ≠ 0 := by
  let x w := (c w).1
  let y w := (c w).2.1
  let z w := (c w).2.2
  let g w := z w * (1-z w) * y w
  let h w := g w * y w
  have dz : HasDerivAt z 0 u := hz ▸ hc.snd.snd.hasDerivAt
  have dg := (dz.mul (dz.const_sub 1)).mul hc.snd.fst.hasDerivAt
  have hg : HasDerivAt g (z u * (1-z u) * deriv y u) u := by
    simpa only [g,y,Pi.mul_def,neg_zero,mul_zero,sub_zero,zero_mul,add_zero,zero_add] using dg
  have hh : DifferentiableAt ℝ h u := hg.differentiableAt.mul hc.snd.fst
  have coeff : deriv x u ≠ 0 ∨ deriv g u ≠ 0 ∨ deriv h u ≠ 0 :=
    hv.imp_right fun hy ↦ Or.inl (hg.deriv ▸ mul_ne_zero
      (mul_ne_zero hi.1.ne' (sub_pos.mpr hi.2).ne') hy)
  filter_upwards [HeightTilt.ae_affine_ne_zero _ _ _ coeff] with a ha eq
  have d := ((hc.fst.hasDerivAt.add (hg.differentiableAt.hasDerivAt.const_mul a.1)).add
    (hh.hasDerivAt.const_mul a.2)).prodMk dz
  have formula : DepthShear.project a c = fun w ↦ (x w + a.1*g w + a.2*h w,z w) := by
    funext w
    rw [DepthShear.project_apply]
    exact Prod.ext (by dsimp [x,y,z,g,h,DepthShear.abscissa]; ring) rfl
  rw [formula] at eq
  exact ha (congrArg Prod.fst (d.deriv.symm.trans eq))

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem countable_critical_levels
    (hc : {p : G.CorePoint | (G.tangent p).2 = 0}.Finite) :
    {p : G.CorePoint | ∃ v : G.CorePoint, (G.tangent v).2 = 0 ∧ (G.location v).2 = (G.location p).2}.Countable := by
  choose A count cover using fun r ↦ DepthShear.exists_countable_height_charts (G.contDiff_projectedCore r).snd
  let crit := {p : G.CorePoint | (G.tangent p).2 = 0}
  let levels := (fun p : G.CorePoint ↦ (G.location p).2) '' crit
  let code (p : G.CorePoint) := (p.1,p.2.val)
  have inj : Function.Injective code := by
    rintro ⟨r,u⟩ ⟨s,v⟩ h
    obtain rfl : r = s := congrArg Prod.fst h
    exact congrArg (Sigma.mk r) (Subtype.ext (congrArg Prod.snd h))
  have atlas := countable_iUnion fun r ↦ (count r).image2 (hc.image (fun p ↦ (G.location p).2)).countable
    (fun f w ↦ (r, f w))
  apply (hc.countable.union (atlas.preimage inj)).mono
  rintro p ⟨v,hv,eq⟩
  by_cases h : (G.tangent p).2 = 0
  · exact Or.inl h
  · obtain ⟨f,hf,inv,_⟩ := cover p.1 p.2.val ((G.deriv_heightFunction p).symm ▸ h)
    exact Or.inr (mem_iUnion.mpr ⟨p.1,f,hf,_,⟨v,hv,eq⟩,Prod.ext rfl inv.self_of_nhds⟩)

/-- For almost every quadratic shear the cores are immersed, each crossing
is a transverse double point, and both of its height velocities are nonzero. -/
theorem ae_regular_localized_shear (Y : Space → ℝ) (sY : ContDiff ℝ ∞ Y)
    (finite : {p : G.CorePoint | (G.tangent p).2 = 0}.Finite)
    (inner : ∀ p : G.CorePoint, (G.tangent p).2 = 0 → G.InteriorParameter p)
    (germ : ∀ p : G.CorePoint, (G.tangent p).2 = 0 → Y =ᶠ[𝓝 (G.coreCurve p.1 p.2)] fun x ↦ x.2.1)
    (apart : ∀ p q : G.CorePoint, p ≠ q → G.location p = G.location q →
      (G.location p).2 ∈ Ioo (0 : ℝ) 1 ∧ Y (G.coreCurve p.1 p.2) ≠ Y (G.coreCurve q.1 q.2)) :
    let c (r : G.Strand) u := let x := G.coreCurve r u; (x.1,Y x,x.2.2)
    ∀ᵐ a : ℝ × ℝ, let loc (p : G.CorePoint) := DepthShear.project a (c p.1) p.2.val
      let vel (p : G.CorePoint) := deriv (DepthShear.project a (c p.1)) p.2.val
      (∀ p, vel p ≠ 0) ∧ ∀ p q, p ≠ q → loc p = loc q →
        (G.tangent p).2 ≠ 0 ∧ (G.tangent q).2 ≠ 0 ∧ pictureArea (vel p) (vel q) ≠ 0 ∧
        ∀ v, loc v = loc p → v = p ∨ v = q := by
  classical
  let X (p : G.CorePoint) := G.coreCurve p.1 p.2.val
  let c (r : G.Strand) u := let x := G.coreCurve r u; (x.1,Y x,x.2.2)
  have sm (r) : ContDiff ℝ ∞ (c r) := (G.contDiff_coreCurve r).fst.prodMk
    ((sY.comp (G.contDiff_coreCurve r)).prodMk (G.contDiff_coreCurve r).snd.snd)
  let crit := {p : G.CorePoint | (G.tangent p).2 = 0}
  let E := {p : G.CorePoint | ∃ v ∈ crit, (G.location v).2 = (G.location p).2}
  have : Countable crit := finite.countable.to_subtype
  have : Countable E := (G.countable_critical_levels finite).to_subtype
  have regular (p : crit) : ∀ᵐ a : ℝ × ℝ, deriv (DepthShear.project a (c p.val.1)) p.val.2.val ≠ 0 := by
    have dz := (G.deriv_heightFunction p.val).trans p.property
    have dep := (germ p.val p.property).comp_tendsto (G.contDiff_coreCurve p.val.1).continuous.continuousAt
    apply ae_shear_vel ((sm _).differentiable (by decide) _) (G.core_height_interior (inner p.val p.property)) dz
    rcases G.core_velocity_ne_zero p.val with hx | hy | hz
    · exact Or.inl hx
    · exact Or.inr (dep.deriv_eq ▸ hy)
    · exact (hz dz).elim
  have avoid (p q : E) : ∀ᵐ a : ℝ × ℝ, (X p).2.2 ∈ Ioo 0 1 → Y (X p) ≠ Y (X q) →
      DepthShear.abscissa a (X p).1 (Y (X p)) (X p).2.2 ≠ DepthShear.abscissa a (X q).1 (Y (X q)) (X p).2.2 := by
    by_cases hz : (X p).2.2 ∈ Ioo 0 1
    · by_cases hy : Y (X p) ≠ Y (X q)
      · let w := (X p).2.2 * (1-(X p).2.2)
        have hw : w ≠ 0 := mul_ne_zero hz.1.ne' (sub_pos.mpr hz.2).ne'
        filter_upwards [HeightTilt.ae_affine_ne_zero ((X p).1-(X q).1) (w*(Y (X p)-Y (X q)))
          (w*(Y (X p)^2-Y (X q)^2)) (Or.inr (Or.inl (mul_ne_zero hw (sub_ne_zero.mpr hy))))] with a ha _ _ he
        apply ha
        dsimp only [DepthShear.abscissa,w] at he ⊢
        linear_combination he
      · exact Eventually.of_forall fun _ _ h ↦ (hy h).elim
    · exact Eventually.of_forall fun _ h ↦ (hz h).elim
  filter_upwards [DepthShear.ae_regular_crossings c sm,ae_all_iff.mpr regular,
    ae_all_iff.mpr (fun p ↦ ae_all_iff.mpr (avoid p))] with a ⟨transverse,triple⟩ reg avoidE
  let loc (p : G.CorePoint) := DepthShear.project a (c p.1) p.2.val
  have crossing {p q : G.CorePoint} (hn : p ≠ q) (eq : loc p = loc q) :
      (X p).2.2 ∈ Ioo 0 1 ∧ Y (X p) ≠ Y (X q) ∧ (G.tangent p).2 ≠ 0 ∧ (G.tangent q).2 ≠ 0 := by
    obtain ⟨hx,hz⟩ := Prod.mk.inj ((DepthShear.project_apply ..).symm.trans (eq.trans (DepthShear.project_apply ..)))
    change (X p).2.2 = (X q).2.2 at hz
    change DepthShear.abscissa a (X p).1 (Y (X p)) (X p).2.2 = DepthShear.abscissa a (X q).1 (Y (X q)) (X q).2.2 at hx
    have hy : Y (X p) ≠ Y (X q) := by
      intro h
      rw [DepthShear.abscissa,DepthShear.abscissa,h,hz] at hx
      exact (apart p q hn (Prod.ext (add_right_cancel hx) hz)).2 h
    have hs := G.in_slab _ (G.core_mem_support p)
    have bound (hb : (X p).2.2 = 0 ∨ (X p).2.2 = 1) : False := by
      have xeq : (X p).1 = (X q).1 := by
        rw [← hz] at hx
        rcases hb with hb | hb <;> simpa only [DepthShear.abscissa,hb,zero_mul,sub_self,mul_zero,add_zero] using hx
      exact hb.elim (apart p q hn (Prod.ext xeq hz)).1.1.ne' (apart p q hn (Prod.ext xeq hz)).1.2.ne
    have hi : (X p).2.2 ∈ Ioo 0 1 := ⟨hs.1.lt_of_ne (fun h ↦ bound (.inl h.symm)),hs.2.lt_of_ne (fun h ↦ bound (.inr h))⟩
    have exc (v : G.CorePoint) (he : (X v).2.2 = (X p).2.2) : (G.tangent v).2 ≠ 0 :=
      fun h ↦ avoidE ⟨p,v,h,he⟩ ⟨q,v,h,he.trans hz⟩ hi hy (by rwa [← hz] at hx)
    exact ⟨hi,hy,exc p rfl,exc q hz.symm⟩
  have dz (p : G.CorePoint) : deriv (fun u ↦ (c p.1 u).2.2) p.2.val = (G.tangent p).2 := G.deriv_heightFunction p
  refine ⟨fun p hp ↦ ?_, fun p q hn he ↦ ?_⟩
  · have d := (((contDiff_fst.prodMk contDiff_snd.snd : ContDiff ℝ ∞ picture).comp
      ((DepthShear.ambientIsotopy a).smooth.comp ((contDiff_const (c := (1 : ℝ))).prodMk (sm p.1)))).differentiable (by decide) p.2.val).hasDerivAt
    have zero := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val d).deriv.trans (congrArg Prod.snd hp)
    exact reg ⟨p,(dz p).symm.trans zero⟩ hp
  · obtain ⟨hi,hy,hp,hq⟩ := crossing hn he
    refine ⟨hp,hq,transverse _ _ _ _ hi (dz p ▸ hp) (dz q ▸ hq) hy he,?_⟩
    intro v hv
    by_contra! ne
    obtain ⟨_,hpv,_,hr⟩ := crossing ne.1.symm hv.symm
    have hqv := (crossing ne.2.symm (he.symm.trans hv.symm)).2.1
    exact triple _ _ _ _ _ _ hi (dz p ▸ hp) (dz q ▸ hq) (dz v ▸ hr) hy hpv hqv he hv.symm

end RibbonSurface

end Turaev94.RibbonGraphs
