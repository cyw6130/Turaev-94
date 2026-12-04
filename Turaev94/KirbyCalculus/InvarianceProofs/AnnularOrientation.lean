/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Turaev94.KirbyCalculus.InvarianceProofs.AnnularSurface

/-!
# The transverse orientation of an embedded annulus

The ordered derivatives of an annular chart give a continuous positive normal.
The normal agrees across the angular seam and descends to the compact image.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Annulus

open Set Topology Function
open scoped ContDiff

private def chartNormal (L : (ℝ × ℝ) →L[ℝ] Space) : Space :=
  let a := L (1,0)
  let b := L (0,1)
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)

private theorem volume_chartNormal_pos (L : (ℝ × ℝ) →L[ℝ] Space) (hL : Injective L) :
    0 < orientedVolume (L (1,0)) (L (0,1)) (chartNormal L) := by
  let a := L (1,0)
  let b := L (0,1)
  let n := chartNormal L
  have vol : orientedVolume a b n = n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 := by
    dsimp [a,b,n,chartNormal,orientedVolume]
    ring
  change 0 < orientedVolume a b n
  rw [vol]
  by_contra! h
  have minors : n.1 = 0 ∧ n.2.1 = 0 ∧ n.2.2 = 0 := by
    constructor
    · nlinarith [sq_nonneg n.1,sq_nonneg n.2.1,sq_nonneg n.2.2]
    constructor <;> nlinarith [sq_nonneg n.1,sq_nonneg n.2.1,sq_nonneg n.2.2]
  obtain ⟨hx,hy,hz⟩ := minors
  change a.2.1*b.2.2 - a.2.2*b.2.1 = 0 at hx
  change a.2.2*b.1 - a.1*b.2.2 = 0 at hy
  change a.1*b.2.1 - a.2.1*b.1 = 0 at hz
  have kernel (x y : ℝ) (e : x • a - y • b = 0) : y = 0 := by
    change x • L (1,0) - y • L (0,1) = 0 at e
    rw [← map_smul, ← map_smul, ← map_sub, ← L.map_zero] at e
    simpa using congrArg Prod.snd (hL e)
  have ha : a = 0 := by
    apply Prod.ext
    · apply kernel b.1
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> linarith
    · apply Prod.ext
      · apply kernel b.2.1
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> linarith
      · apply kernel b.2.2
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> linarith
  exact (one_ne_zero (α := ℝ)) (congrArg Prod.fst (hL (ha.trans L.map_zero.symm)))

/-- The chart orientation of a regular embedded annulus is represented by a continuous
transverse field on its support, including both boundary circles. -/
theorem exists_positive_normal (A : Annulus) :
    ∃ N : Space → Space, ContinuousOn N A.support ∧ A.positivelyOriented N := by
  classical
  let v (u : ℝ × ℝ) := chartNormal (fderiv ℝ A.param u)
  have cont : Continuous v := by
    have d := A.smooth.continuous_fderiv (by simp)
    have da := d.clm_apply (continuous_const (y := ((1,0) : ℝ × ℝ)))
    have db := d.clm_apply (continuous_const (y := ((0,1) : ℝ × ℝ)))
    exact ((da.snd.fst.mul db.snd.snd).sub (da.snd.snd.mul db.snd.fst)).prodMk
      (((da.snd.snd.mul db.fst).sub (da.fst.mul db.snd.snd)).prodMk
        ((da.fst.mul db.snd.fst).sub (da.snd.fst.mul db.fst)))
  let e : unitSquare → A.support := fun u ↦ ⟨_,u,u.property,rfl⟩
  have hcont : Continuous e := (A.smooth.continuous.comp continuous_subtype_val).subtype_mk _
  have onto : Surjective e := by
    rintro ⟨_,u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  let : CompactSpace unitSquare := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let N (p : Space) := if h : p ∈ A.support then v (surjInv onto ⟨p,h⟩).val else 0
  have atParam (u : unitSquare) : N (A.param u) = v u := by
    have h : A.param u ∈ A.support := (e u).property
    simp only [N,dite_eq_left h]
    apply congrArg chartNormal
    apply A.fderiv_eq_of_param_eq (surjInv onto (e u)).property u.property
    exact congrArg Subtype.val (rightInverse_surjInv onto (e u))
  refine ⟨N,continuousOn_iff_continuous_domRestrict.mpr ?_,fun u hu ↦ ?_⟩
  · apply (hcont.isClosedMap.isQuotientMap hcont onto).continuous_iff.mpr
    exact (cont.comp continuous_subtype_val).congr fun u ↦ (atParam u).symm
  · rw [atParam ⟨u,hu⟩]
    exact volume_chartNormal_pos _ (A.immersion u hu)

end Turaev94.RibbonGraphs.Annulus
