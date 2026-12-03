/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainCompression
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Reading transverse orientations from embedded patches

The positive cone at a point of an embedded rectangle or cylinder is
independent of its preimage. At the cut of a cylinder this uses equality
of the derivatives of the periodic chart, including along both boundary circles.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

/-- Positivity of one ambient vector at a particular parameter value. -/
def SmoothPatch.PositiveAt (P : SmoothPatch) (p : ℝ × ℝ) (v : Space) : Prop :=
  0 < orientedVolume (fderiv ℝ P.param p (1,0)) (fderiv ℝ P.param p (0,1)) v

theorem Rectangle.mem_orientedSupport_iff (P : Rectangle) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) (v : Space) :
    (P.param p,v) ∈ P.orientedSupport ↔ P.PositiveAt p v := by
  constructor
  · rintro ⟨q,hq,he,h⟩
    exact P.embedding hq hp he ▸ h
  · exact fun h ↦ ⟨p,hp,rfl,h⟩

private theorem annular_cut_derivative (D : Annulus) {u : ℝ} (hu : u ∈ Icc 0 1) :
    fderiv ℝ D.param (1,u) = fderiv ℝ D.param (0,u) := by
  let p : ℝ × ℝ := (0,u)
  let shift (q : ℝ × ℝ) := q + (1,0)
  have hx : shift p = (1,u) := by simp [p,shift]
  have hp : p ∈ unitSquare := ⟨⟨le_rfl,zero_le_one⟩,hu⟩
  have hshift : HasFDerivAt shift (ContinuousLinearMap.id ℝ _) p := (hasFDerivAt_id p).add_const _
  have hd := ((D.smooth.differentiable (by decide) (shift p)).hasFDerivAt.comp p hshift).hasFDerivWithinAt (s := unitSquare)
  have he : EqOn D.param (D.param ∘ shift) unitSquare := fun q hq ↦ (D.periodic q.2 hq.2 q.1).symm.trans
    (congrArg D.param (Prod.ext rfl (add_zero _).symm))
  have hd' := hd.congr he (he hp)
  have unique : UniqueDiffWithinAt ℝ unitSquare p := (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) p hp
  have eq := hd'.fderivWithin unique
  rw [fderivWithin_eq_fderiv unique (D.smooth.differentiable (by decide) p)] at eq
  simpa only [ContinuousLinearMap.comp_id,hx] using eq.symm

theorem Annulus.mem_orientedSupport_iff (D : Annulus) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) (v : Space) :
    (D.param p,v) ∈ D.orientedSupport ↔ D.PositiveAt p v := by
  have cut (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
      ∃ z ∈ Ico 0 1 ×ˢ Icc 0 1, D.param z = D.param q ∧ fderiv ℝ D.param z = fderiv ℝ D.param q := by
    obtain ⟨x,u⟩ := q
    rcases hq.1.2.lt_or_eq with h|h
    · exact ⟨_,⟨⟨hq.1.1,h⟩,hq.2⟩,rfl,rfl⟩
    · change x = 1 at h
      subst x
      exact ⟨(0,u),⟨⟨le_rfl,zero_lt_one⟩,hq.2⟩,by simpa using (D.periodic u hq.2 0).symm,
        (annular_cut_derivative D hq.2).symm⟩
  constructor
  · rintro ⟨q,hq,he,h⟩
    obtain ⟨x,hx,ex,dx⟩ := cut p hp
    obtain ⟨y,hy,ey,dy⟩ := cut q hq
    have eq := D.embedding hx hy (ex.trans (he.symm.trans ey.symm))
    change D.PositiveAt q v at h
    unfold SmoothPatch.PositiveAt at *
    rwa [← dx,eq,dy]
  · exact fun h ↦ ⟨p,hp,rfl,h⟩

/-- Compression preserves positivity at every parameter point. -/
theorem SmoothPatch.compress_positiveAt_iff (P : SmoothPatch) (a : ℝ) (p : ℝ × ℝ) (w : Space) :
    (P.compress a).PositiveAt p (compressLinear w) ↔ P.PositiveAt p w := by
  unfold SmoothPatch.PositiveAt
  change 0 < orientedVolume (fderiv ℝ (compressHeight a ∘ P.param) p _) (fderiv ℝ (compressHeight a ∘ P.param) p _) _ ↔ _
  rw [fderiv_comp p (hasFDerivAt_compressHeight a _).differentiableAt
    (P.smooth.differentiable (by decide) p),(hasFDerivAt_compressHeight a _).fderiv]
  simp [orientedVolume_compressLinear]

end Turaev94.RibbonGraphs
