/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseBranches
public import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding

/-!
# Transverse core projections relative to the slab boundary

A height-preserving shear of the Morse projection separates every pair at an exceptional
height, including every band-end height. At the remaining heights the regular-branch
calculation makes all multiple points transverse and excludes triple points. Both
perturbations are ambient isotopies of the slab.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Filter MeasureTheory Set
open scoped ContDiff

namespace DepthShear

private theorem ae_abscissa_ne {x y X Y z : ℝ} (hz : z ∈ Ioo 0 1) (hy : y ≠ Y) :
    ∀ᵐ a : ℝ × ℝ, abscissa a x y z ≠ abscissa a X Y z := by
  let w := z * (1-z)
  have hw : w ≠ 0 := mul_ne_zero hz.1.ne' (sub_pos.mpr hz.2).ne'
  filter_upwards [HeightTilt.ae_affine_ne_zero (x-X) (w*(y-Y)) (w*(y*y-Y*Y))
    (Or.inr (Or.inl (mul_ne_zero hw (sub_ne_zero.mpr hy))))] with a ha he
  apply ha
  dsimp only [abscissa, w] at he ⊢
  linear_combination he

private theorem ae_preserves_velocity {c : ℝ → Space} {u : ℝ}
    (hc : DifferentiableAt ℝ c u) (reg : deriv (picture ∘ c) u ≠ 0)
    (horizontal : deriv (fun w ↦ (c w).2.2) u = 0) :
    ∀ᵐ a : ℝ × ℝ, deriv (project a c) u ≠ 0 := by
  let x v := (c v).1
  let y v := (c v).2.1
  let z v := (c v).2.2
  let g v := z v * (1-z v) * y v
  let h v := g v * y v
  have hg : DifferentiableAt ℝ g u :=
    (hc.snd.snd.mul ((differentiableAt_const _).sub hc.snd.snd)).mul hc.snd.fst
  have hh : DifferentiableAt ℝ h u := hg.mul hc.snd.fst
  have hx : deriv x u ≠ 0 := fun he ↦ reg
    ((hc.fst.hasDerivAt.prodMk hc.snd.snd.hasDerivAt).deriv.trans (Prod.ext he horizontal))
  filter_upwards [HeightTilt.ae_affine_ne_zero (deriv x u) (deriv g u) (deriv h u)
    (Or.inl hx)] with a ha hzero
  have dx := (hc.fst.hasDerivAt.add (hg.hasDerivAt.const_mul a.1)).add (hh.hasDerivAt.const_mul a.2)
  have d := dx.prodMk hc.snd.snd.hasDerivAt
  have eq : project a c = fun v ↦ (x v + a.1 * g v + a.2 * h v, z v) := by
    funext v
    rw [project_apply]
    exact Prod.ext (by dsimp [x,y,z,g,h,abscissa]; ring) rfl
  rw [eq] at hzero
  exact ha (congrArg Prod.fst (d.deriv.symm.trans hzero))

end DepthShear

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem countable_height_preimage (z : G.Strand → ℝ → ℝ)
    (hz : ∀ r, ContDiff ℝ ∞ (z r))
    (hc : {p : G.CorePoint | deriv (z p.1) p.2.val = 0}.Countable)
    {S : Set ℝ} (hS : S.Countable) : {p : G.CorePoint | z p.1 p.2.val ∈ S}.Countable := by
  choose A count cover using fun r ↦ DepthShear.exists_countable_height_charts (hz r)
  let code (p : G.CorePoint) := (p.1, p.2.val)
  have inj : Function.Injective code := by
    rintro ⟨r,u⟩ ⟨s,v⟩ h
    obtain rfl : r = s := congrArg Prod.fst h
    exact congrArg (Sigma.mk r) (Subtype.ext (congrArg Prod.snd h))
  have sheets := countable_iUnion fun r ↦ (count r).image2 hS (fun f w ↦ (r, f w))
  apply (hc.union (sheets.preimage inj)).mono
  intro p hp
  by_cases hd : deriv (z p.1) p.2.val = 0
  · exact Or.inl hd
  · obtain ⟨f,hf,h,_⟩ := cover p.1 p.2.val hd
    exact Or.inr (mem_iUnion.mpr ⟨p.1, f, hf, _, hp, Prod.ext rfl h.self_of_nhds⟩)

private theorem moved_core_boundary_depth (I : AmbientIsotopy) (p : G.CorePoint)
    (h : (I.endpoint (G.coreCurve p.1 p.2)).2.2 = 0 ∨
      (I.endpoint (G.coreCurve p.1 p.2)).2.2 = 1) :
    (I.endpoint (G.coreCurve p.1 p.2)).2.1 = 0 := by
  let x := G.coreCurve p.1 p.2
  have hm := G.core_mem_support p
  have hs : x ∈ slab := G.in_slab x hm
  have he : I.endpoint x = x := (I.symm.fixed 1 ⟨zero_le_one,le_rfl⟩ _ h).symm.trans
    (I.leftInvOn_endpoint hs)
  change (I.endpoint x).2.1 = 0
  rw [he]
  change (I.endpoint x).2.2 = 0 ∨ (I.endpoint x).2.2 = 1 at h
  rw [he] at h
  have mem : (x.1,x.2.1,x.2.2) ∈ G.support := hm
  rcases h with lo | hi
  · rw [lo] at mem
    obtain ⟨_, hp⟩ := (G.mem_bottom_iff _ _).mp mem
    exact hp.2.1
  · rw [hi] at mem
    obtain ⟨_, hp⟩ := (G.mem_top_iff _ _).mp mem
    exact hp.2.1

/-- Every collection of ribbon cores has a single boundary-fixing ambient isotopy to an
immersed Morse projection with only interior transverse double points. Both branches at
each crossing have regular height. -/
theorem exists_transverse_morse_core_projection :
    ∃ I : AmbientIsotopy, let c (r : G.Strand) := I.endpoint ∘ G.coreCurve r
      let loc (p : G.CorePoint) := picture (c p.1 p.2)
      let vel (p : G.CorePoint) := deriv (picture ∘ c p.1) p.2.val
      let z r u := (c r u).2.2
      (∀ p, vel p ≠ 0) ∧ {p : G.CorePoint | deriv (z p.1) p.2.val = 0}.Finite ∧
      (∀ p : G.CorePoint, deriv (z p.1) p.2.val = 0 → G.InteriorParameter p ∧
        ((IsLocalMin (z p.1) p.2.val ∧ 0 < deriv (deriv (z p.1)) p.2.val) ∨
        (IsLocalMax (z p.1) p.2.val ∧ deriv (deriv (z p.1)) p.2.val < 0))) ∧
      ∀ p q, p ≠ q → loc p = loc q →
        (c p.1 p.2.val).2.1 ≠ (c q.1 q.2.val).2.1 ∧
        G.InteriorParameter p ∧ G.InteriorParameter q ∧
        (vel p).2 ≠ 0 ∧ (vel q).2 ≠ 0 ∧ pictureArea (vel p) (vel q) ≠ 0 ∧
        ∀ v, loc v = loc p → v = p ∨ v = q := by
  classical
  obtain ⟨I, reg, finite, morse⟩ := G.exists_regular_morse_core_projection
  let c (r : G.Strand) := I.endpoint ∘ G.coreCurve r
  let z r u := (c r u).2.2
  let point (p : G.CorePoint) := c p.1 p.2.val
  have smooth (r : G.Strand) : ContDiff ℝ ∞ (c r) :=
    I.smooth.comp (contDiff_const.prodMk (G.contDiff_coreCurve r))
  have inj : Function.Injective point := fun p q h ↦ G.injective_corePoint
    (I.leftInvOn_endpoint.injOn (G.in_slab _ (G.core_mem_support p))
      (G.in_slab _ (G.core_mem_support q)) h)
  let crit := {p : G.CorePoint | deriv (z p.1) p.2.val = 0}
  let ends := range fun v : G.Strand × Bool ↦ z v.1 (if v.2 then 1 else 0)
  let exceptional := (fun p : G.CorePoint ↦ (point p).2.2) '' crit ∪ ends
  let E := {p : G.CorePoint | (point p).2.2 ∈ exceptional}
  have hcrit : crit.Finite := finite
  have : Countable crit := hcrit.countable.to_subtype
  have : Countable E := (G.countable_height_preimage z (fun r ↦ (smooth r).snd.snd)
    hcrit.countable ((hcrit.image _).countable.union (countable_range _))).to_subtype
  have avoids (p q : E) : ∀ᵐ a : ℝ × ℝ, (point p).2.2 ∈ Ioo 0 1 →
      (point p).2.1 ≠ (point q).2.1 → DepthShear.abscissa a (point p).1 (point p).2.1 (point p).2.2 ≠
        DepthShear.abscissa a (point q).1 (point q).2.1 (point p).2.2 := by
    by_cases hz : (point p).2.2 ∈ Ioo 0 1
    · by_cases hd : (point p).2.1 ≠ (point q).2.1
      · filter_upwards [DepthShear.ae_abscissa_ne (x := (point p).1) (X := (point q).1)
          hz hd] with a ha _ _
        exact ha
      · exact Eventually.of_forall fun _ _ h ↦ (hd h).elim
    · exact Eventually.of_forall fun _ h ↦ (hz h).elim
  obtain ⟨a, ⟨⟨transverse,triple⟩,avoid,regular⟩⟩ := ((DepthShear.ae_regular_crossings c smooth).and
    ((ae_all_iff.mpr (fun p ↦ ae_all_iff.mpr (avoids p))).and
      (ae_all_iff.mpr (fun p : crit ↦ DepthShear.ae_preserves_velocity
        ((smooth p.val.1).differentiable (by decide) _) (reg p.val) p.property)))).exists
  let proj (p : G.CorePoint) := DepthShear.project a (c p.1) p.2.val
  let vel (p : G.CorePoint) := deriv (DepthShear.project a (c p.1)) p.2.val
  have loc (p : G.CorePoint) : proj p =
      (DepthShear.abscissa a (point p).1 (point p).2.1 (point p).2.2, (point p).2.2) :=
    DepthShear.project_apply ..
  have dz (p : G.CorePoint) : (vel p).2 = deriv (z p.1) p.2.val := by
    let f := DepthShear.project a (c p.1)
    have d : DifferentiableAt ℝ f p.2.val :=
      (((contDiff_fst.prodMk contDiff_snd.snd : ContDiff ℝ ∞ picture).comp
        ((DepthShear.ambientIsotopy a).smooth.comp (contDiff_const.prodMk
          (smooth p.1)))).differentiable (by decide)) _
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val d.hasDerivAt).deriv.symm
  have crossing {p q : G.CorePoint} (ne : p ≠ q) (eq : proj p = proj q) :
      (point p).2.1 ≠ (point q).2.1 ∧ (point p).2.2 ∈ Ioo 0 1 ∧ p ∉ E ∧ q ∉ E := by
    obtain ⟨hx,hz⟩ := Prod.mk.inj ((loc p).symm.trans (eq.trans (loc q)))
    have hd : (point p).2.1 ≠ (point q).2.1 := by
      intro h
      rw [DepthShear.abscissa, DepthShear.abscissa, h, hz] at hx
      exact ne (inj (Prod.ext (add_right_cancel hx) (Prod.ext h hz)))
    have hs := I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ (G.in_slab _ (G.core_mem_support p))
    have boundary (h : (point p).2.2 = 0 ∨ (point p).2.2 = 1) : False :=
      hd ((G.moved_core_boundary_depth I p h).trans (G.moved_core_boundary_depth I q (hz ▸ h)).symm)
    have hi : (point p).2.2 ∈ Ioo 0 1 :=
      ⟨hs.1.lt_of_ne (fun h ↦ boundary (.inl h.symm)), hs.2.lt_of_ne (fun h ↦ boundary (.inr h))⟩
    have iffE : p ∈ E ↔ q ∈ E := (congrArg (· ∈ exceptional) hz).to_iff
    have hp : p ∉ E := fun h ↦ avoid ⟨p,h⟩ ⟨q,iffE.mp h⟩ hi hd (hz ▸ hx)
    exact ⟨hd, hi, hp, fun h ↦ hp (iffE.mpr h)⟩
  have heightReg {p : G.CorePoint} (hp : p ∉ E) : deriv (z p.1) p.2.val ≠ 0 :=
    fun h ↦ hp (Or.inl ⟨p,h,rfl⟩)
  have interiorParam {p : G.CorePoint} (hp : p ∉ E) : G.InteriorParameter p := by
    obtain ⟨r | r,u⟩ := p
    · have hu : u.val ∈ Icc (0 : ℝ) 1 := u.property
      exact ⟨hu.1.lt_of_ne (fun he ↦ hp (Or.inr ⟨(.inl r, false), congrArg (z _) he⟩)),
        hu.2.lt_of_ne (fun he ↦ hp (Or.inr ⟨(.inl r, true), congrArg (z _) he.symm⟩))⟩
    · trivial
  refine ⟨I.trans (DepthShear.ambientIsotopy a), ?_, finite, morse, ?_⟩
  · intro p
    by_cases h : p ∈ crit
    · exact regular ⟨p,h⟩
    · exact fun he ↦ h ((dz p).symm.trans (congrArg Prod.snd he))
  · intro p q hn he
    obtain ⟨hd,hi,hp,hq⟩ := crossing hn he
    refine ⟨hd, interiorParam hp, interiorParam hq, (dz p).symm ▸ heightReg hp,
      (dz q).symm ▸ heightReg hq, transverse _ _ _ _ hi (heightReg hp) (heightReg hq) hd he, ?_⟩
    intro v hv
    by_contra! none
    obtain ⟨hdv,_,_,hr⟩ := crossing none.1.symm hv.symm
    have hqv := (crossing none.2.symm (he.symm.trans hv.symm)).1
    exact triple _ _ _ _ _ _ hi (heightReg hp) (heightReg hq) (heightReg hr) hd hdv hqv he hv.symm

end RibbonSurface

end Turaev94.RibbonGraphs
