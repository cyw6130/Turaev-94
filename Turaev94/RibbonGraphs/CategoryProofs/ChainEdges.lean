/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainInterval
public import Turaev94.RibbonGraphs.CategoryProofs.ChainSlices
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Edge-preserving reparametrizations of a band

Normalizing a collar changes the longitudinal and transverse coordinates in
succession. Expressing the changes in inward coordinates permits the same
construction at either base. Both bases and both lateral edges are preserved.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

/-- An oriented reparametrization of a rectangle that carries each of its four
edges onto itself. -/
structure BandReparam extends SquareReparam where
  base_image : ∀ e : Base, toFun '' (Icc (0:ℝ) 1 ×ˢ {e.coordinate}) = Icc 0 1 ×ˢ {e.coordinate}
  side_image : ∀ e : Base, toFun '' ({e.coordinate} ×ˢ Icc (0:ℝ) 1) = {e.coordinate} ×ˢ Icc 0 1

namespace BandReparam

/-- The identity change of band parameters. -/
noncomputable def refl : BandReparam where
  toFun := id
  smooth := contDiff_id
  bijective := bijOn_id _
  positive p _ := by simp [stripDet]
  base_image _ := image_id _
  side_image _ := image_id _

/-- Apply first `f`, then `g`, to the band parameters. -/
noncomputable def trans (f g : BandReparam) : BandReparam where
  toFun := g.toFun ∘ f.toFun
  smooth := g.smooth.comp f.smooth
  bijective := g.bijective.comp f.bijective
  positive p hp := by
    let F := fderiv ℝ f.toFun p
    let G := fderiv ℝ g.toFun (f.toFun p)
    rw [fderiv_comp p (g.smooth.differentiable (by decide) _) (f.smooth.differentiable (by decide) p)]
    have expand (u : ℝ × ℝ) : G u = u.1 • G (1,0) + u.2 • G (0,1) := by
      rw [← map_smul,← map_smul,← map_add]; congr 1; simp
    have eq : stripDet (G.comp F) = stripDet G*stripDet F := by
      simp only [stripDet,ContinuousLinearMap.comp_apply,expand (F (1,0)),expand (F (0,1))]
      change (_*(_ : ℝ)+_*_)*(_*_+_*_) - (_*_+_*_)*(_*_+_*_) = _
      ring
    exact eq.symm ▸ mul_pos (g.positive _ (f.bijective.mapsTo hp)) (f.positive _ hp)
  base_image e := by rw [image_comp, f.base_image, g.base_image]
  side_image e := by rw [image_comp, f.side_image, g.side_image]

end BandReparam

private theorem coord_image (a : Base) : a.atDistance '' Icc (0:ℝ) 1 = Icc 0 1 := by
  apply Subset.antisymm (image_subset_iff.mpr a.mapsTo_atDistance)
  exact fun t ht ↦ ⟨_,a.mapsTo_atDistance ht,a.atDistance_involutive t⟩

private theorem hd_distance (a : Base) (t : ℝ) : HasDerivAt a.atDistance a.inwardSign t := by
  change HasDerivAt (fun z ↦ a.coordinate+z*a.inwardSign) _ t
  simpa only [one_mul,id_eq] using ((hasDerivAt_id t).mul_const a.inwardSign).const_add a.coordinate

namespace IntervalReparam

private theorem at_coordinate (g : IntervalReparam) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (e : Base) :
    g.toFun (x,e.coordinate) = e.coordinate := by
  cases e with
  | bottom => exact g.at_zero x hx
  | top => exact g.at_one x hx

private theorem coordinate_mem (e : Base) : e.coordinate ∈ Icc (0:ℝ) 1 := by
  cases e <;> norm_num [Base.coordinate]

/-- Regard the longitudinal change as a change fixing all four edges setwise. -/
noncomputable def longitudinalEdges (g : IntervalReparam) : BandReparam where
  toSquareReparam := g.longitudinal
  base_image e := by
    ext ⟨u,t⟩
    constructor
    · rintro ⟨⟨x,z⟩,⟨hx,rfl⟩,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hx,g.at_coordinate _ hx e⟩
    · rintro ⟨hu,rfl⟩
      exact ⟨_,⟨hu,rfl⟩,Prod.ext rfl (g.at_coordinate u hu e)⟩
  side_image e := by
    ext ⟨u,t⟩
    constructor
    · rintro ⟨⟨x,z⟩,⟨rfl,hz⟩,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨rfl,(g.bijective _ (coordinate_mem e)).mapsTo hz⟩
    · rintro ⟨rfl,ht⟩
      obtain ⟨z,hz,he⟩ := (g.bijective _ (coordinate_mem e)).surjOn ht
      exact ⟨(e.coordinate,z),⟨rfl,hz⟩,Prod.ext rfl he⟩

/-- Regard the transverse change as a change fixing all four edges setwise. -/
noncomputable def transverseEdges (g : IntervalReparam) : BandReparam where
  toSquareReparam := g.transverse
  base_image e := by
    ext ⟨u,t⟩
    constructor
    · rintro ⟨⟨x,z⟩,⟨hx,rfl⟩,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨(g.bijective _ (coordinate_mem e)).mapsTo hx,rfl⟩
    · rintro ⟨hu,rfl⟩
      obtain ⟨z,hz,he⟩ := (g.bijective _ (coordinate_mem e)).surjOn hu
      exact ⟨(z,e.coordinate),⟨hz,rfl⟩,Prod.ext he rfl⟩
  side_image e := by
    ext ⟨u,t⟩
    constructor
    · rintro ⟨⟨x,z⟩,⟨rfl,hz⟩,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨g.at_coordinate _ hz e,hz⟩
    · rintro ⟨rfl,ht⟩
      exact ⟨(e.coordinate,t),⟨rfl,ht⟩,Prod.ext (g.at_coordinate t ht e) rfl⟩

/-- Conjugate a longitudinal interval change by inward distance from `a`. -/
noncomputable def fromBase (g : IntervalReparam) (a : Base) : IntervalReparam where
  toFun p := a.atDistance (g.toFun (p.1,a.atDistance p.2))
  smooth := by
    have hs : ContDiff ℝ ∞ a.atDistance := contDiff_const.add (contDiff_id.mul contDiff_const)
    exact hs.comp (g.smooth.comp (contDiff_fst.prodMk (hs.comp contDiff_snd)))
  bijective x hx := by
    have b : BijOn a.atDistance (Icc (0:ℝ) 1) (Icc 0 1) :=
      ⟨a.mapsTo_atDistance,a.atDistance_involutive.injective.injOn,(coord_image a).ge⟩
    exact b.comp ((g.bijective x hx).comp b)
  positive x hx t ht := by
    have v := g.positive x hx _ (a.mapsTo_atDistance ht)
    have hg : Differentiable ℝ (fun z ↦ g.toFun (x,z)) :=
      (g.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
    have dh := (hd_distance a _).comp t (((hg _).hasDerivAt).comp t (hd_distance a t))
    change 0 < deriv (a.atDistance ∘ (fun z ↦ g.toFun (x,z)) ∘ a.atDistance) t
    rw [dh.deriv]
    cases a <;> simpa [Base.inwardSign] using v

/-- Index a transverse change by inward distance from `a`. -/
noncomputable def indexedFromBase (g : IntervalReparam) (a : Base) : IntervalReparam where
  toFun p := g.toFun (a.atDistance p.1,p.2)
  smooth := g.smooth.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  bijective x hx := g.bijective (a.atDistance x) (a.mapsTo_atDistance hx)
  positive x hx := g.positive (a.atDistance x) (a.mapsTo_atDistance hx)

end IntervalReparam

/-- Apply the width change at a free end, then its height change, both measured from `a`. -/
noncomputable def collarReparam (a : Base) (g h : IntervalReparam) : BandReparam :=
  ((h.indexedFromBase a).transverseEdges).trans (g.fromBase a).longitudinalEdges

theorem collarReparam_apply (a : Base) (g h : IntervalReparam) (u t : ℝ) :
    (collarReparam a g h).toFun (u,t) =
      (h.toFun (a.atDistance t,u), a.atDistance (g.toFun (h.toFun (a.atDistance t,u),a.atDistance t))) := rfl

end Turaev94.RibbonGraphs
