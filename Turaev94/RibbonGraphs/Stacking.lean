/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The surface obtained by vertical stacking

Stack the underlying subsets of two ribbon graphs using the affine changes of height in I.2.3.
The stacked subset has a product neighborhood across the entire joining plane. This gives a
single regular defining function there, including the lateral endpoints of the boundary
intervals.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

noncomputable section

/-- Embed the unit slab between heights `a` and `a + 1/2`. -/
def compressHeight (a : ℝ) (p : Space) : Space := (p.1, p.2.1, a + p.2.2 / 2)

/-- The union of the compressed lower and upper surfaces, with their common boundary identified
pointwise in the plane at height `1/2`. -/
def stackedSupport (G : RibbonSurface k l) (H : RibbonSurface l m) : Set Space :=
  compressHeight 0 '' G.support ∪ compressHeight (1 / 2) '' H.support

theorem isCompact_stackedSupport (G : RibbonSurface k l) (H : RibbonSurface l m) :
    IsCompact (stackedSupport G H) :=
  (G.isCompact.image (by unfold compressHeight; fun_prop)).union
    (H.isCompact.image (by unfold compressHeight; fun_prop))

theorem mem_compressHeight_image (a : ℝ) (S : Set Space) (x y z : ℝ) :
    (x,y,z) ∈ compressHeight a '' S ↔ (x,y,2 * (z - a)) ∈ S := by
  constructor
  · rintro ⟨⟨s,t,h⟩, hp, he⟩
    change (s,t,a+h/2) = (x,y,z) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,hz⟩ := he
    have ht : 2 * (z - a) = h := by linarith
    rwa [ht]
  · intro hp
    refine ⟨(x,y,2*(z-a)), hp, ?_⟩
    change (x,y,a+2*(z-a)/2) = (x,y,z)
    congr 2
    linarith

theorem mem_stackedSupport_iff (G : RibbonSurface k l) (H : RibbonSurface l m) (x y z : ℝ) :
    (x,y,z) ∈ stackedSupport G H ↔ (x,y,2*z) ∈ G.support ∨ (x,y,2*z-1) ∈ H.support := by
  rw [stackedSupport, Set.mem_union, mem_compressHeight_image, mem_compressHeight_image, sub_zero]
  rw [show 2 * (z - 1 / 2) = 2 * z - 1 by ring]

theorem mem_standardInterval_change_height {n : ℕ} (i : Fin n) (x y z w : ℝ) :
    (x,y,z) ∈ standardInterval i z ↔ (x,y,w) ∈ standardInterval i w := by
  simp only [standardInterval, mem_ofPred_eq, and_true]

/-- Both halves agree with the same union of vertical rectangles throughout a uniform
neighborhood of the joint. -/
theorem stackedSupport_joint_collar (G : RibbonSurface k l) (H : RibbonSurface l m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y z : ℝ, z ∈ Icc (1/2 - δ) (1/2 + δ) →
      ((x,y,z) ∈ stackedSupport G H ↔ ∃ i : Fin l, (x,y,z) ∈ standardInterval i z) := by
  obtain ⟨a, ha, _, _, lower⟩ := G.collars
  obtain ⟨b, hb, _, upper, _⟩ := H.collars
  let d := min a b
  have hd : 0 < d := lt_min ha hb
  have hda : d ≤ a := min_le_left _ _
  have hdb : d ≤ b := min_le_right _ _
  refine ⟨d/2, by linarith, fun x y z hz ↦ ?_⟩
  have za : 1 - a ≤ 2*z := by linarith [hz.1]
  have zb : 2*z-1 ≤ b := by linarith [hz.2]
  rw [mem_stackedSupport_iff]
  constructor
  · rintro (h|h)
    · obtain ⟨i,hi⟩ := (lower _ ⟨za, (G.in_slab _ h).2⟩).1 h
      exact ⟨i, (mem_standardInterval_change_height i x y _ _).1 hi⟩
    · obtain ⟨i,hi⟩ := (upper _ ⟨(H.in_slab _ h).1, zb⟩).1 h
      exact ⟨i, (mem_standardInterval_change_height i x y _ _).1 hi⟩
  · rintro ⟨i,hi⟩
    rcases le_total (2*z) 1 with h|h
    · exact Or.inl ((lower _ ⟨za,h⟩).2 ⟨i, (mem_standardInterval_change_height i x y _ _).1 hi⟩)
    · exact Or.inr ((upper _ ⟨by linarith,zb⟩).2
        ⟨i, (mem_standardInterval_change_height i x y _ _).1 hi⟩)

/-- Linear part of expansion of a half-height slab back to unit height. -/
def expandLinear : Space →L[ℝ] Space :=
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz).prod (2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz))

/-- Expand a half-height slab whose bottom is at height `a`. -/
def expandHeight (a : ℝ) (p : Space) : Space :=
  (0,0,-2*a) + expandLinear p

theorem expandHeight_apply (a : ℝ) (x y z : ℝ) :
    expandHeight a (x,y,z) = (x,y,2*z-2*a) := by
  change (0+x,0+y,-2*a+(2:ℕ) • z) = _
  rw [zero_add,zero_add,two_nsmul]
  congr 2
  ring

theorem expandLinear_surjective : Function.Surjective expandLinear := by
  rintro ⟨x,y,z⟩
  refine ⟨(x,y,z/2),?_⟩
  change (x,y,(2:ℕ) • (z/2)) = (x,y,z)
  rw [two_nsmul]
  congr 2
  ring

/-- Pull back a local regular defining function under the affine change of height. -/
theorem exists_regular_level_of_compression (G : RibbonSurface k l) (a : ℝ) (S W : Set Space)
    (hW : IsOpen W) (p : Space) (hp : p ∈ W) (h : expandHeight a p ∈ G.support)
    (hw : ∀ x ∈ W ∩ S, expandHeight a x ∈ G.support) :
    ∃ (U : Set Space) (g : Space → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ S, g x = 0 := by
  obtain ⟨V,g,hV,hpV,hg,hd,hzero⟩ := G.smooth_seams _ h
  have he : ContDiff ℝ ∞ (expandHeight a) := contDiff_const.add expandLinear.contDiff
  refine ⟨W ∩ expandHeight a ⁻¹' V, g ∘ expandHeight a,
    hW.inter (hV.preimage he.continuous), ⟨hp,hpV⟩, hg.comp he, ?_, ?_⟩
  · have he' : HasFDerivAt (expandHeight a) expandLinear p :=
      expandLinear.hasFDerivAt.const_add _
    rw [((hg.differentiable (by simp) _).hasFDerivAt.comp p he').fderiv]
    intro ho
    apply hd
    apply DFunLike.ext
    intro v
    obtain ⟨w,rfl⟩ := expandLinear_surjective v
    exact DFunLike.congr_fun ho w
  · rintro x ⟨⟨hx,hVx⟩,hS⟩
    exact hzero _ ⟨hVx,hw x ⟨hx,hS⟩⟩

/-- The entire stacked support is locally contained in a regular smooth sheet, including the
two boundaries and every point directly on the joining plane. -/
theorem stackedSupport_locally_regular (G : RibbonSurface k l) (H : RibbonSurface l m)
    (p : Space) (hp : p ∈ stackedSupport G H) :
    ∃ (U : Set Space) (g : Space → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ stackedSupport G H, g x = 0 := by
  have cont : Continuous fun p : Space ↦ p.2.2 := continuous_snd.comp continuous_snd
  rcases lt_trichotomy p.2.2 (1/2) with hlo|heq|hhi
  · let W := {x : Space | x.2.2 < 1/2}
    have h : ∀ x ∈ W ∩ stackedSupport G H, expandHeight 0 x ∈ G.support := by
      rintro ⟨x,y,z⟩ ⟨hx,hS⟩
      change z < 1/2 at hx
      rw [expandHeight_apply, mul_zero, sub_zero]
      obtain h | h := (mem_stackedSupport_iff G H x y z).1 hS
      · exact h
      · have hzero : 0 ≤ 2*z-1 := (H.in_slab _ h).1
        linarith
    exact exists_regular_level_of_compression G 0 _ W (isOpen_lt cont continuous_const)
      p hlo (h p ⟨hlo,hp⟩) h
  · obtain ⟨δ,hδ,hc⟩ := stackedSupport_joint_collar G H
    let yCoord := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    refine ⟨(fun p : Space ↦ p.2.2) ⁻¹' Ioo (1/2-δ) (1/2+δ), yCoord,
      isOpen_Ioo.preimage cont, ⟨by linarith,by linarith⟩, yCoord.contDiff, ?_, ?_⟩
    · rw [yCoord.hasFDerivAt.fderiv]
      intro ho
      have hy := DFunLike.congr_fun ho (0,1,0)
      norm_num [yCoord] at hy
    · rintro ⟨x,y,z⟩ ⟨⟨hz,hz'⟩,hs⟩
      obtain ⟨j,hj⟩ := (hc x y z ⟨hz.le,hz'.le⟩).1 hs
      exact hj.2.1
  · let W := {x : Space | 1/2 < x.2.2}
    have h : ∀ x ∈ W ∩ stackedSupport G H, expandHeight (1/2) x ∈ H.support := by
      rintro ⟨x,y,z⟩ ⟨hx,hS⟩
      change 1/2 < z at hx
      rw [expandHeight_apply, show 2*(1/2 : ℝ) = 1 by norm_num]
      obtain h | h := (mem_stackedSupport_iff G H x y z).1 hS
      · have hone : 2*z ≤ 1 := (G.in_slab _ h).2
        linarith
      · exact h
    exact exists_regular_level_of_compression H (1/2) _ W (isOpen_lt continuous_const cont)
      p hhi (h p ⟨hhi,hp⟩) h

end

end Turaev94.RibbonGraphs
