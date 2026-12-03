/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition

/-!
# Closing a periodic strip into an annulus

In a chain chart the second coordinate follows the directed core. Annular
charts use the first coordinate as angle. The change from angle and radius
to strip coordinates is `(1 - radius, angle)`, which preserves orientation
and takes the circle of radius zero to the directed side at width one.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

namespace SmoothPatch

private def stripCoordinates (p : ℝ × ℝ) : ℝ × ℝ := (1-p.2,p.1)

private noncomputable def stripRotation : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem hasFDerivAt_stripCoordinates (p : ℝ × ℝ) :
    HasFDerivAt stripCoordinates stripRotation p :=
  (hasFDerivAt_snd.const_sub 1).prodMk hasFDerivAt_fst

private theorem stripCoordinates_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    stripCoordinates p ∈ unitSquare :=
  ⟨⟨sub_nonneg.mpr hp.2.2, sub_le_self 1 hp.2.1⟩,hp.1⟩

/-- Close a longitudinally periodic strip, using half-open injectivity at the cut. -/
noncomputable def close (P : SmoothPatch)
    (period : ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (fun t ↦ P.param (x,t)) 1)
    (emb : InjOn P.param (Icc 0 1 ×ˢ Ico 0 1)) : Annulus where
  param := fun p ↦ P.param (1-p.2,p.1)
  smooth := P.smooth.comp ((contDiff_const.sub contDiff_snd).prodMk contDiff_fst)
  immersion p hp := by
    change Function.Injective (fderiv ℝ (P.param ∘ stripCoordinates) p)
    rw [fderiv_comp p (P.smooth.differentiable (by decide) _)
      (hasFDerivAt_stripCoordinates p).differentiableAt, (hasFDerivAt_stripCoordinates p).fderiv]
    apply Function.Injective.comp (P.immersion _ (stripCoordinates_mem hp))
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    obtain ⟨hy,hx⟩ := Prod.mk.inj h
    exact Prod.ext hx (neg_inj.mp hy)
  periodic r hr := period (1-r) ⟨sub_nonneg.mpr hr.2,sub_le_self 1 hr.1⟩
  embedding := by
    intro p hp q hq h
    have mem {s : ℝ × ℝ} (hs : s ∈ Ico 0 1 ×ˢ Icc 0 1) :
        stripCoordinates s ∈ Icc 0 1 ×ˢ Ico 0 1 :=
      ⟨⟨sub_nonneg.mpr hs.2.2,sub_le_self _ hs.2.1⟩,hs.1⟩
    obtain ⟨hr,ht⟩ := Prod.mk.inj (emb (mem hp) (mem hq) h)
    exact Prod.ext ht (sub_right_inj.mp hr)
  increasing := true

variable (P : SmoothPatch)
    (period : ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (fun t ↦ P.param (x,t)) 1)
    (emb : InjOn P.param (Icc 0 1 ×ˢ Ico 0 1))

private theorem close_volume (p : ℝ × ℝ) (v : Space) :
    let D := fderiv ℝ (P.close period emb).param p
    let E := fderiv ℝ P.param (stripCoordinates p)
    orientedVolume (D (1,0)) (D (0,1)) v = orientedVolume (E (1,0)) (E (0,1)) v := by
  change orientedVolume (fderiv ℝ (P.param ∘ stripCoordinates) p (1,0))
    (fderiv ℝ (P.param ∘ stripCoordinates) p (0,1)) v = _
  rw [fderiv_comp p (P.smooth.differentiable (by decide) _)
    (hasFDerivAt_stripCoordinates p).differentiableAt, (hasFDerivAt_stripCoordinates p).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [show stripRotation (1,0) = (0,1) by simp [stripRotation],
    show stripRotation (0,1) = -((1,0) : ℝ × ℝ) by simp [stripRotation], map_neg]
  simp [orientedVolume]
  ring

theorem close_orientedSupport : (P.close period emb).orientedSupport = P.orientedSupport := by
  ext ⟨x,v⟩
  constructor
  · rintro ⟨p,hp,he,h⟩
    exact ⟨_,stripCoordinates_mem hp,he,(close_volume P period emb p v) ▸ h⟩
  · rintro ⟨⟨u,t⟩,hp,he,h⟩
    let p : ℝ × ℝ := (t,1-u)
    have ep : stripCoordinates p = (u,t) := by simp [stripCoordinates,p]
    have hm : p ∈ unitSquare := ⟨hp.2,sub_nonneg.mpr hp.1.2,sub_le_self 1 hp.1.1⟩
    refine ⟨p,hm,(congrArg P.param ep).trans he,?_⟩
    rw [close_volume,ep]
    exact h

theorem close_support : (P.close period emb).support = P.support := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,stripCoordinates_mem hp,rfl⟩
  · rintro ⟨⟨u,t⟩,hp,rfl⟩
    exact ⟨(t,1-u),⟨hp.2,sub_nonneg.mpr hp.1.2,sub_le_self 1 hp.1.1⟩,
      congrArg P.param (show (1-(1-u),t) = (u,t) by simp)⟩

theorem close_directedBoundary :
    (P.close period emb).directedBoundary = (fun t ↦ P.param (1,t)) '' Icc 0 1 := by
  apply image_congr
  intro t _
  change P.param (1-0,t) = _
  rw [sub_zero]

end SmoothPatch

end Turaev94.RibbonGraphs
