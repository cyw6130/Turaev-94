/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods

/-!
# Putting compact surgery data into the open ribbon slab

A surgery link is compact but its original height is unrestricted. First
shear points above and below the slab to the right of the old graph. There
compress their heights about the middle plane. Both maps have explicit
smooth inverses and fix the original graph throughout. Their action on the
picture plane is independent of depth.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real
open scoped ContDiff

noncomputable section

private def shift (δ M z : ℝ) : ℝ :=
  (2 * M + 2) * (smoothTransition ((δ - z) / δ) + smoothTransition ((z - (1 - δ)) / δ))

private def factor (M t x : ℝ) : ℝ :=
  1 + t ^ 2 * (4 * M) * smoothTransition (x - M)

private theorem factor_pos {M : ℝ} (hM : 0 < M) (t x : ℝ) : 0 < factor M t x := by
  unfold factor
  have := smoothTransition.nonneg (x - M)
  positivity

private theorem smooth_shift (δ M : ℝ) : ContDiff ℝ ∞ (shift δ M) := by
  unfold shift
  exact contDiff_const.mul ((smoothTransition.contDiff.comp (by fun_prop)).add
    (smoothTransition.contDiff.comp (by fun_prop)))

private theorem smooth_factor (M : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ factor M p.1 p.2) := by
  unfold factor
  exact contDiff_const.add (((contDiff_fst.pow 2).mul contDiff_const).mul
    (smoothTransition.contDiff.comp (by fun_prop)))

private def shiftX (δ M : ℝ) (u : ℝ × Space) : Space :=
  (u.2.1 + u.1 * shift δ M u.2.2.2, u.2.2)

private def unshiftX (δ M : ℝ) (u : ℝ × Space) : Space :=
  (u.2.1 - u.1 * shift δ M u.2.2.2, u.2.2)

private def compressZ (M : ℝ) (u : ℝ × Space) : Space :=
  (u.2.1, u.2.2.1, 1/2 + (u.2.2.2 - 1/2) / factor M u.1 u.2.1)

private def expandZ (M : ℝ) (u : ℝ × Space) : Space :=
  (u.2.1, u.2.2.1, 1/2 + (u.2.2.2 - 1/2) * factor M u.1 u.2.1)

private def position (δ M : ℝ) (hM : 0 < M) : SpaceIsotopy where
  forward u := compressZ M (u.1,shiftX δ M u)
  backward u := unshiftX δ M (u.1,expandZ M u)
  smooth := by
    have hx : ContDiff ℝ ∞ (shiftX δ M) :=
      (contDiff_snd.fst.add (contDiff_fst.mul ((smooth_shift δ M).comp contDiff_snd.snd.snd))).prodMk
        contDiff_snd.snd
    have hf : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ factor M p.1 p.2.1) :=
      (smooth_factor M).comp (contDiff_fst.prodMk contDiff_snd.fst)
    have hz : ContDiff ℝ ∞ (compressZ M) :=
      contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
        (contDiff_const.add ((contDiff_snd.snd.snd.sub contDiff_const).div hf
          (fun x ↦ (factor_pos hM x.1 x.2.1).ne'))))
    exact hz.comp (contDiff_fst.prodMk hx)
  smooth_inv := by
    have hx : ContDiff ℝ ∞ (unshiftX δ M) :=
      (contDiff_snd.fst.sub (contDiff_fst.mul ((smooth_shift δ M).comp contDiff_snd.snd.snd))).prodMk
        contDiff_snd.snd
    have hf : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ factor M p.1 p.2.1) :=
      (smooth_factor M).comp (contDiff_fst.prodMk contDiff_snd.fst)
    have hz : ContDiff ℝ ∞ (expandZ M) :=
      contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
        (contDiff_const.add ((contDiff_snd.snd.snd.sub contDiff_const).mul hf)))
    exact hx.comp (contDiff_fst.prodMk hz)
  left_inv t _ p := by
    simp [compressZ, expandZ, shiftX, unshiftX, (factor_pos hM ..).ne']
  right_inv t _ p := by
    simp [compressZ, expandZ, shiftX, unshiftX, (factor_pos hM ..).ne']
  start p := by simp [compressZ, shiftX, factor]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Put a compact set into the open slab by an ambient isotopy relative to a
closed ribbon graph. The viewing depth stays fixed throughout. -/
theorem SurgeryPair.exists_isotopy_into_openSlab {m : ℕ} (P : SurgeryPair C m)
    (S : Set Space) (hS : IsCompact S) :
    ∃ I : SpaceIsotopy, (∀ t p, p ∈ P.graph.surface.support → I.forward (t,p) = p) ∧
      (∀ t (p : Space), (I.forward (t,p)).2.1 = p.2.1) ∧
      ∀ p ∈ S, (I.forward (1,p)).2.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨δ,hδ,hhalf,low,high⟩ := P.graph.surface.collars
  let region := S ∪ P.graph.surface.support
  have compact : IsCompact region := hS.union P.graph.surface.isCompact
  obtain ⟨M,hM,bound⟩ := compact.isBounded.subset_closedBall_lt 1 0
  have hpos : 0 < M := zero_lt_one.trans hM
  have bounds {p : Space} (hp : p ∈ region) : |p.1| ≤ M ∧ |p.2.2| ≤ M := by
    have hb := Metric.mem_closedBall.mp (bound hp)
    rw [dist_zero_right, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hb
    exact ⟨hb.1,hb.2.2⟩
  refine ⟨position δ M hpos, ?_, fun _ _ ↦ rfl, ?_⟩
  · intro t p hp
    have hs := P.graph.surface.in_slab p hp
    have hz : δ < p.2.2 := lt_of_not_ge fun h ↦ by
      obtain ⟨i,_⟩ := (low p ⟨hs.1,h⟩).mp hp
      exact i.elim0
    have hz' : p.2.2 < 1 - δ := lt_of_not_ge fun h ↦ by
      obtain ⟨i,_⟩ := (high p ⟨h,hs.2⟩).mp hp
      exact i.elim0
    have hx := (le_abs_self p.1).trans (bounds (Or.inr hp)).1
    have hshift : shift δ M p.2.2 = 0 := by
      simp [shift, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) hδ.le),
        smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz'.le) hδ.le)]
    simp [position, shiftX, compressZ, hshift, factor,
      smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]
  · intro p hp
    obtain ⟨hx,hz⟩ := bounds (Or.inl hp)
    let x := p.1 + shift δ M p.2.2
    change 0 < 1/2 + (p.2.2 - 1/2) / factor M 1 (p.1 + 1 * shift δ M p.2.2) ∧
      1/2 + (p.2.2 - 1/2) / factor M 1 (p.1 + 1 * shift δ M p.2.2) < 1
    rw [one_mul]
    have hf : 1 ≤ factor M 1 x := by
      unfold factor
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (smoothTransition.nonneg _))
    have hfpos := factor_pos hpos 1 x
    change 0 < 1/2 + (p.2.2 - 1/2) / factor M 1 x ∧ 1/2 + (p.2.2 - 1/2) / factor M 1 x < 1
    suffices h : -(factor M 1 x) / 2 < p.2.2 - 1/2 ∧ p.2.2 - 1/2 < factor M 1 x / 2 by
      have lo : -1/2 < (p.2.2 - 1/2) / factor M 1 x := (lt_div_iff₀ hfpos).2 (by linarith [h.1])
      have hi : (p.2.2 - 1/2) / factor M 1 x < 1/2 := (div_lt_iff₀ hfpos).2 (by linarith [h.2])
      exact ⟨by linarith, by linarith⟩
    by_cases inside : p.2.2 ∈ Ioo (0 : ℝ) 1
    · exact ⟨by linarith [inside.1], by linarith [inside.2]⟩
    · have moved : 1 ≤ smoothTransition ((δ - p.2.2) / δ) +
          smoothTransition ((p.2.2 - (1 - δ)) / δ) := by
        by_cases below : p.2.2 ≤ 0
        · rw [smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))]
          linarith [smoothTransition.nonneg ((p.2.2 - (1 - δ)) / δ)]
        · have above : 1 ≤ p.2.2 := le_of_not_gt fun h ↦ inside ⟨lt_of_not_ge below,h⟩
          rw [smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith :
            δ ≤ p.2.2 - (1 - δ)))]
          linarith [smoothTransition.nonneg ((δ - p.2.2) / δ)]
      have far : 1 ≤ x - M := by
        dsimp [x, shift]
        nlinarith [(abs_le.mp hx).1,
          mul_nonneg (by linarith : 0 ≤ 2 * M + 2) (sub_nonneg.mpr moved)]
      rw [factor, smoothTransition.one_of_one_le far]
      constructor <;> linarith [abs_le.mp hz |>.1, abs_le.mp hz |>.2]

end
end Turaev94.KirbyCalculus
